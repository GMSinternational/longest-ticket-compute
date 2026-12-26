"""certs/ の証明書を、Python の整数演算で検査し、Lean の検査用ファイルを書き出す。

  python compute/check_certs.py [出力先のフォルダ]

各証明書について、次を確かめる。
  1. 記録された経路が有効な片道経路で、その長さが T - 1 である。
  2. 分枝限定法の木の各葉で、双対による上界が D T を下回る（bnb.check）。
出力先を与えると、証明書ごとに Lean のデータファイル（export_lean.py）と、
記録した経路が最長であること（`longest`）を、検査器の正しさの定理から導くファイルを書き出す。
計算は、カーネルで行う（`decide +kernel`）。
"""
from __future__ import annotations

import json
import pathlib
import sys

from bnb import Model, check
from export_lean import main as export
from lopdata import load
from route import is_valid, length

ROOT = pathlib.Path(__file__).resolve().parent.parent
CERTS = sorted((ROOT / "certs").glob("*.json"))


def lean_name(path: pathlib.Path) -> str:
    return path.stem.capitalize()


def check_one(path: pathlib.Path) -> bool:
    c = json.load(open(path, encoding="utf-8"))
    net = load(c["regions"])
    r = c["route"]
    route_ok = is_valid(net, r["verts"], r["edges"]) and length(net, r["edges"]) == r["length"] == c["T"] - 1
    m = Model(net, c["T"])
    for S, u, w in c["cuts"]:
        m.add_cut(set(S), u, w)
    tree_ok = check(m, c["tree"])
    print(f"{path.name}: longest {r['length']} (0.1 km), route {route_ok}, tree {tree_ok}")
    return route_ok and tree_ok


def write_lean(path: pathlib.Path, out: pathlib.Path) -> None:
    name = lean_name(path)
    data = out / f"{name}.lean"
    export(str(path), name, str(data))
    src = data.read_text(encoding="utf-8")
    src = src.replace("import LeanFormal.Railway.LongestTicket.Check\n",
                      "import LeanFormal.Railway.LongestTicket.Main\n")
    data.write_text(src + f"""
open LongestTicket.Data.{name} in
/-- 記録した経路は、この地域の路線網で最長である。 -/
theorem LongestTicket.Data.{name}.longest : LongestTicket.IsLongest net route :=
  LongestTicket.isLongest_of_check (c := cert) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

#print axioms LongestTicket.Data.{name}.longest
""", encoding="utf-8")


def main() -> int:
    if not CERTS:
        print("certs/ に証明書がない")
        return 1
    ok = all([check_one(p) for p in CERTS])
    if len(sys.argv) > 1:
        out = pathlib.Path(sys.argv[1])
        out.mkdir(parents=True, exist_ok=True)
        for p in CERTS:
            write_lean(p, out)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

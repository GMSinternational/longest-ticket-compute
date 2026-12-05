"""路線網データ（nue-of-k/lop の TSV 形式）を読み、最長片道切符問題のグラフを作る。

流儀：営業キロで測る（第4フィールド）。JR 鉄道線のみ（ファイル中でコメントアウト
された BRT・私鉄の枝は読まない）。その他の流儀はファイルの既定（コメントアウト
されていない行）に従う。

- 事業者名が '-' の枝（地域ファイル同士をつなぐための仮の枝）は読まない。
- 選んだ粁程が 0 の枝（実乗可能粁程の計算専用の追加枝）は読まない。
"""
from __future__ import annotations

import dataclasses
import pathlib


@dataclasses.dataclass(frozen=True)
class Edge:
    company: str
    line: str
    u: str
    v: str
    w: int  # 営業粨程（0.1 km 単位）
    tags: tuple[str, ...]  # 制約（'+g', '-g', '*g', ':g'）


@dataclasses.dataclass
class Net:
    vertices: list[str]
    edges: list[Edge]

    def vid(self) -> dict[str, int]:
        return {name: i for i, name in enumerate(self.vertices)}


def read_tsv(path: pathlib.Path, field: int = 4) -> list[Edge]:
    out = []
    for raw in path.read_text(encoding="utf-8").splitlines():
        line = raw.split("#", 1)[0]
        if not line.strip():
            continue
        f = line.split("\t")
        if len(f) < 7:
            raise ValueError(f"{path}: 7 fields expected: {raw!r}")
        company, name, u, v = f[0], f[1], f[2], f[3]
        if company == "-":
            continue
        w = int(f[field])
        if w == 0:
            continue
        tags = tuple(t for t in (f[7].split(",") if len(f) > 7 else []) if t.strip())
        for t in tags:
            if t[0] not in "+-*:":
                raise ValueError(f"unknown tag {t!r}")
        if u == v:
            raise ValueError(f"self loop: {raw!r}")
        out.append(Edge(company, name, u, v, w, tags))
    return out


def build(paths: list[pathlib.Path], field: int = 4) -> Net:
    edges: list[Edge] = []
    seen = {}
    for p in paths:
        for e in read_tsv(p, field):
            key = (e.company, e.line, frozenset((e.u, e.v)))
            if key in seen:
                if seen[key] != e:
                    raise ValueError(f"conflicting duplicate: {seen[key]} vs {e}")
                continue
            seen[key] = e
            edges.append(e)
    names = sorted({x for e in edges for x in (e.u, e.v)})
    return Net(names, edges)


def groups(net: Net):
    """制約グループ。disj[g] = (plus, minus), excl[g] = (star, colon) の枝番号の組。"""
    disj: dict[str, tuple[list[int], list[int]]] = {}
    excl: dict[str, tuple[list[int], list[int]]] = {}
    for i, e in enumerate(net.edges):
        for t in e.tags:
            k, g = t[0], t[1:]
            if k in "+-":
                disj.setdefault(g, ([], []))[0 if k == "+" else 1].append(i)
            else:
                excl.setdefault(g, ([], []))[0 if k == "*" else 1].append(i)
    return disj, excl


DATA = pathlib.Path(__file__).resolve().parent.parent / "data" / "nue-lop"
REGIONS = ["hokkaido", "honshu", "kyushu", "shikoku"]


def load(regions: list[str], field: int = 4) -> Net:
    return build([DATA / f"{r}.tsv" for r in regions], field)


if __name__ == "__main__":
    for rs in [["shikoku"], ["hokkaido"], ["kyushu"], ["honshu"], REGIONS]:
        n = load(rs)
        d, x = groups(n)
        print(rs, "V", len(n.vertices), "E", len(n.edges), "W", sum(e.w for e in n.edges),
              "disj", len(d), "excl", len(x))

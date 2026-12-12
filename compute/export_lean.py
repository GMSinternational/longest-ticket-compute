"""証明書（bnb.py の JSON）と路線網を、Lean のデータファイルに書き出す。

  python export_lean.py cert.json Kyushu out.lean

Lean 側の `LongestTicket.Net` と `LongestTicket.Cert` の値 `net`、`cert`、`route` を定義する。
"""
from __future__ import annotations

import json
import sys

from bnb import Model
from lopdata import groups, load


def lean_list(xs, per_line=8):
    xs = list(xs)
    if not xs:
        return "[]"
    lines = []
    for i in range(0, len(xs), per_line):
        lines.append(", ".join(xs[i:i + per_line]))
    return "[" + ",\n    ".join(lines) + "]"


def tree_lean(node, out):
    if "leaf" in node:
        ys = sorted((int(k), v) for k, v in node["leaf"].items())
        out.append("(.leaf " + lean_list(f"({k}, {v})" for k, v in ys) + ")")
    else:
        out.append(f"(.node {node['var']} ")
        tree_lean(node["zero"], out)
        out.append(" ")
        tree_lean(node["one"], out)
        out.append(")")


def main(cert_path, name, out_path):
    c = json.load(open(cert_path, encoding="utf-8"))
    net = load(c["regions"])
    T, D = c["T"], c["D"]
    m = Model(net, T)
    for S, u, w in c["cuts"]:
        m.add_cut(set(S), u, w)
    amax = max(abs(a) for r, _, _ in m.rows for a in r.values())
    cmax = max(e.w for e in net.edges)

    mags = []

    def walk(node):
        if "leaf" in node:
            mags.append(sum(node["leaf"].values()) * amax + D * cmax)
        else:
            walk(node["zero"])
            walk(node["one"])

    walk(c["tree"])
    # 余白 K：n * 2^(W-K) < 2^W - 1 のため。成分の大きさの上界 < 2^(W-K-1) のため W を決める。
    K = (m.n + 1).bit_length()
    W = K + 1 + max(mags).bit_length()
    disj, excl = groups(net)
    vid = net.vid()
    edges = [f"⟨{vid[e.u]}, {vid[e.v]}, {e.w}⟩" for e in net.edges]
    dj = [f"({lean_list(map(str, p))}, {lean_list(map(str, q))})" for _, (p, q) in sorted(disj.items())]
    ex = [f"({lean_list(map(str, p))}, {lean_list(map(str, q))})" for _, (p, q) in sorted(excl.items())]
    cuts = [f"⟨{sum(1 << v for v in S)}, {u}, {w}⟩" for S, u, w in c["cuts"]]
    tr = []
    tree_lean(c["tree"], tr)
    r = c["route"]
    names = "\n".join(f"-- {i}: {s}" for i, s in enumerate(net.vertices))
    src = f"""/-
自動生成（longest-ticket-compute/compute/export_lean.py）。手で編集しない。
地域：{', '.join(c['regions'])}。データ：nue-of-k/lop の TSV（流儀：営業キロ、JR 鉄道線のみ）。
-/
import LeanFormal.Railway.LongestTicket.Check

namespace LongestTicket.Data.{name}

open LongestTicket

set_option maxRecDepth 100000

/-
駅の番号：
{names}
-/

def net : Net where
  nV := {len(net.vertices)}
  edges := {lean_list(edges, 6)}
  disj := {lean_list(dj, 1)}
  excl := {lean_list(ex, 1)}

/-- 最長の有効経路（長さ {r['length']}、0.1 km 単位）。 -/
def route : Route where
  verts := {lean_list(map(str, r['verts']), 20)}
  edges := {lean_list(map(str, r['edges']), 20)}

def cert : Cert where
  T := {T}
  D := {D}
  W := {W}
  K := {K}
  cuts := {lean_list(cuts, 4)}
  tree := {''.join(tr)}

end LongestTicket.Data.{name}
"""
    open(out_path, "w", encoding="utf-8").write(src)
    print(f"wrote {out_path}: W={W}, K={K}, cuts={len(cuts)}, rows={len(m.rows)}")


if __name__ == "__main__":
    main(*sys.argv[1:])

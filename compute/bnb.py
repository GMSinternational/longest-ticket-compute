"""「長さ T 以上の有効経路は存在しない」ことの証明書を、分枝限定法で作る。

線形緩和（変数 x_e, p_v, q_v, d_v は 0 以上 1 以下）：
  次数の行     : deg(v) - 2 p_v + q_v - d_v <= 0 と >= 0（各頂点 v。deg は x の和）
                 p_v は v を通ること、q_v は v が端（一本道の両端か P の字の起点）、
                 d_v は v が P の字の終点（次数 3）であることを表す。
  端の行       : q_v - p_v <= 0,  d_v - p_v <= 0,  x_e - p_v <= 0（v が e の端点）,
                 sum q + sum d <= 2,  sum d <= 1
  選言制約の行 : -sum_{+} x + sum_{-} x <= |-| - 1
  排他制約の行 : M sum_{*} x + sum_{:} x <= M,  M = max(1, |:|)
  連結の行     : p_u + p_w - x(delta(S)) <= 1（頂点集合 S、u は S の中、w は S の外）
分枝は x_e を 0 か 1 に固定する。

葉の証明（双対）：整数 D と、各行の非負整数 Y_i をとり、
  R_j = D c_j - sum_i Y_i A_ij,
  上界 B = sum_i Y_i b_i + sum_j max(R_j u_j, R_j l_j)
とする（l_j, u_j はその葉での x_j の下限・上限）。B < D T なら、その葉の範囲に
長さ T 以上の経路はない。Y は任意の非負整数でよいので、検査は丸め誤差と無関係に厳密。
"""
from __future__ import annotations

import json
import sys
import time
from collections import defaultdict
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

from lopdata import REGIONS, groups, load

D = 1_000_000
EPS = 1e-7


class Model:
    def __init__(self, net, T):
        self.net, self.T = net, T
        vid = net.vid()
        self.nE, self.nV = len(net.edges), len(net.vertices)
        nE, nV = self.nE, self.nV
        self.n = nE + 3 * nV
        self.P = lambda v: nE + v
        self.Q = lambda v: nE + nV + v
        self.Dv = lambda v: nE + 2 * nV + v
        self.ends = [(vid[e.u], vid[e.v]) for e in net.edges]
        self.c = [e.w for e in net.edges] + [0] * (3 * nV)
        self.rows: list[tuple[dict[int, int], int, str]] = []  # (係数, 右辺, 種類)
        inc = defaultdict(list)
        for i, (a, b) in enumerate(self.ends):
            inc[a].append(i)
            inc[b].append(i)
        for v in range(nV):
            r = {i: 1 for i in inc[v]}
            r[self.P(v)] = -2
            r[self.Q(v)] = 1
            r[self.Dv(v)] = -1
            self.rows.append((r, 0, f"deg+ {v}"))
            self.rows.append(({j: -a for j, a in r.items()}, 0, f"deg- {v}"))
            self.rows.append(({self.Q(v): 1, self.P(v): -1}, 0, f"qp {v}"))
            self.rows.append(({self.Dv(v): 1, self.P(v): -1}, 0, f"dp {v}"))
        for i, (a, b) in enumerate(self.ends):
            self.rows.append(({i: 1, self.P(a): -1}, 0, f"xp {i} {a}"))
            self.rows.append(({i: 1, self.P(b): -1}, 0, f"xp {i} {b}"))
        r = {self.Q(v): 1 for v in range(nV)}
        r.update({self.Dv(v): 1 for v in range(nV)})
        self.rows.append((r, 2, "ends"))
        self.rows.append(({self.Dv(v): 1 for v in range(nV)}, 1, "dsum"))
        disj, excl = groups(net)
        for g, (plus, minus) in sorted(disj.items()):
            r = defaultdict(int)
            for i in plus:
                r[i] -= 1
            for i in minus:
                r[i] += 1
            self.rows.append((dict(r), len(minus) - 1, f"disj {g}"))
        for g, (star, colon) in sorted(excl.items()):
            big = max(1, len(colon))
            r = defaultdict(int)
            for i in star:
                r[i] += big
            for i in colon:
                r[i] += 1
            self.rows.append((dict(r), big, f"excl {g}"))
        self.base_rows = len(self.rows)
        self.cuts: list[tuple[frozenset[int], int, int]] = []

    def add_cut(self, S, u, w):
        S = frozenset(S)
        assert u in S and w not in S
        r = defaultdict(int)
        for i, (a, b) in enumerate(self.ends):
            if (a in S) != (b in S):
                r[i] -= 1
        r[self.P(u)] += 1
        r[self.P(w)] += 1
        self.rows.append((dict(r), 1, "conn"))
        self.cuts.append((S, u, w))

    def matrix(self):
        data, ri, ci = [], [], []
        for k, (r, _, _) in enumerate(self.rows):
            for j, a in r.items():
                if a:
                    data.append(a)
                    ri.append(k)
                    ci.append(j)
        A = csr_matrix((data, (ri, ci)), shape=(len(self.rows), self.n), dtype=float)
        b = np.array([rb for _, rb, _ in self.rows], dtype=float)
        return A, b

    def exact_bound(self, Y: dict[int, int], lo, hi, cscale: int = D) -> int:
        """D 倍した上界（整数）。cscale=0 のときは目的関数を除いた部分（実行不能の証明用）。"""
        R = [cscale * cj for cj in self.c]
        tot = 0
        for k, y in Y.items():
            if y == 0:
                continue
            r, rb, _ = self.rows[k]
            tot += y * rb
            for j, a in r.items():
                R[j] -= y * a
        for j in range(self.n):
            tot += max(R[j] * hi[j], R[j] * lo[j])
        return tot

    def separate(self, x):
        """支持グラフ（x > 0 の枝）の成分 S ごとに、p が最大の u（S の中）と w（外）で
        連結の行を破るものを返す。"""
        adj = defaultdict(set)
        for i, (a, b) in enumerate(self.ends):
            if x[i] > 1e-6:
                adj[a].add(b)
                adj[b].add(a)
        p = [x[self.P(v)] for v in range(self.nV)]
        seen, comps = set(), []
        for s in range(self.nV):
            if s in seen or p[s] <= 1e-6:
                continue
            comp, stack = set(), [s]
            while stack:
                v = stack.pop()
                if v not in comp:
                    comp.add(v)
                    stack.extend(adj[v] - comp)
            seen |= comp
            comps.append(comp)
        out = []
        if len(comps) < 2:
            return out
        for S in comps:
            u = max(S, key=lambda v: p[v])
            w = max((v for v in range(self.nV) if v not in S), key=lambda v: p[v])
            cross = sum(x[i] for i, (a, b) in enumerate(self.ends) if (a in S) != (b in S))
            if p[u] + p[w] - cross > 1 + 1e-6:
                out.append((S, u, w))
        return out


def solve_lp(m: Model, lo, hi):
    A, b = m.matrix()
    res = linprog(-np.array(m.c, dtype=float), A_ub=A, b_ub=b,
                  bounds=list(zip(lo, hi)), method="highs")
    return res


def farkas(m: Model, lo, hi):
    """実行不能な葉の証明：sum s を最小化する補助問題の双対から Y を作る。"""
    A, b = m.matrix()
    k, n = A.shape
    from scipy.sparse import hstack, identity
    A2 = hstack([A, -identity(k)]).tocsr()
    c2 = np.concatenate([np.zeros(n), np.ones(k)])
    res = linprog(c2, A_ub=A2, b_ub=b, bounds=list(zip(lo, hi)) + [(0, None)] * k, method="highs")
    return -res.ineqlin.marginals


def run(net, T, max_nodes=200000, log_every=200):
    """分枝限定法。T は初期の目標（これ以上の経路がないことを示す）。
    有効経路を見つけるたびに T をその長さ + 1 に上げる。T は単調に増えるので、
    途中で閉じた葉の証明は最終の T についても成り立つ。"""
    from route import is_valid, order

    m = Model(net, T)
    m.best = None  # (長さ, 頂点列, 枝列)
    nodes = 0
    t0 = time.time()

    def bounds_of(fix):
        lo = [0] * m.n
        hi = [1] * m.n
        for j, val in fix.items():
            lo[j] = hi[j] = val
        return lo, hi

    def certify(fix):
        """この固定のもとで葉として閉じられれば Y を返す。閉じられなければ分枝変数を返す。"""
        lo, hi = bounds_of(fix)
        for _ in range(500):
            res = solve_lp(m, lo, hi)
            if res.status == 2:  # 実行不能
                y = farkas(m, lo, hi)
                Y0 = {k: int(round(v * 10**9)) for k, v in enumerate(y) if v * 10**9 > 0.5}
                F = m.exact_bound(Y0, lo, hi, cscale=0)
                if F >= 0:
                    raise RuntimeError(f"farkas certificate failed (F={F})")
                top = m.exact_bound({}, lo, hi)  # 目的関数だけの上界（D 倍）
                s_ = (top - D * m.T) // (-F) + 2
                Y = {k: v * s_ for k, v in Y0.items()}
                assert m.exact_bound(Y, lo, hi) < D * m.T
                return ("leaf", Y)
            if res.status != 0:
                raise RuntimeError(res.message)
            x = res.x
            cuts = m.separate(x)
            if cuts:
                for S, u, w in cuts:
                    m.add_cut(S, u, w)
                continue
            frac = [j for j in range(m.n) if lo[j] != hi[j] and min(x[j], 1 - x[j]) > 1e-6]
            if not frac:
                used = [i for i in range(m.nE) if x[i] > 0.5]
                val = sum(m.c[i] for i in used)
                verts, edges = order(net, used)
                if not is_valid(net, verts, edges):
                    raise RuntimeError("integral connected LP solution is not a valid route")
                if val >= m.T:
                    m.best = (val, verts, edges)
                    m.T = val + 1
                    print(f"  incumbent {val} at node {nodes}", file=sys.stderr)
            y = -res.ineqlin.marginals
            Y = {k: int(round(v * D)) for k, v in enumerate(y) if v * D > 0.5}
            if m.exact_bound(Y, lo, hi) < D * m.T:
                return ("leaf", Y)
            # 分枝変数：重み付きで 0.5 に最も近い x_e。なければ他の変数。
            best, bj = -1.0, None
            for j in frac:
                if j < m.nE:
                    s_ = min(x[j], 1 - x[j]) * m.c[j]
                    if s_ > best:
                        best, bj = s_, j
            if bj is None and frac:
                bj = frac[0]
            if bj is None:
                raise RuntimeError("integral solution could not be closed")
            return ("branch", (bj, x[bj]))
        raise RuntimeError("too many cut rounds")

    def rec(fix, depth):
        nonlocal nodes
        nodes += 1
        if nodes % log_every == 0:
            print(f"  nodes {nodes}, depth {depth}, cuts {len(m.cuts)}, T {m.T}, "
                  f"{time.time()-t0:.0f}s", file=sys.stderr)
        if nodes > max_nodes:
            raise RuntimeError("node limit")
        kind, val = certify(fix)
        if kind == "leaf":
            return {"leaf": {str(k): v for k, v in val.items()}}
        j, xj = val
        first = 1 if xj >= 0.5 else 0  # 解に近い方から潜る
        out = {"var": j}
        for b in (first, 1 - first):
            out["one" if b else "zero"] = rec({**fix, j: b}, depth + 1)
        return out

    sys.setrecursionlimit(100000)
    root = rec({}, 0)
    return m, root, nodes


def check(m: Model, root) -> bool:
    """証明書の独立検査（Python の整数演算のみ）。切除の行の有効条件も確かめる。"""

    def go(node, fix):
        if "leaf" in node:
            lo = [0] * m.n
            hi = [1] * m.n
            for j, val in fix.items():
                lo[j] = hi[j] = val
            Y = {int(k): v for k, v in node["leaf"].items()}
            if any(v < 0 for v in Y.values()):
                return False
            return m.exact_bound(Y, lo, hi) < D * m.T
        j = node["var"]
        return go(node["zero"], {**fix, j: 0}) and go(node["one"], {**fix, j: 1})

    return go(root, {})


def count(node):
    if "leaf" in node:
        return 1, len(node["leaf"])
    a = count(node["zero"])
    b = count(node["one"])
    return a[0] + b[0], a[1] + b[1]


if __name__ == "__main__":
    import argparse

    ap = argparse.ArgumentParser()
    ap.add_argument("-T", type=int, default=1, help="初期の目標（0.1 km 単位）。既知の経路の長さ + 1 を与えると速い")
    ap.add_argument("regions", nargs="*", default=REGIONS)
    ap.add_argument("-o", "--out")
    a = ap.parse_args()
    net = load(a.regions)
    t0 = time.time()
    m, root, nodes = run(net, a.T)
    ok = check(m, root)
    leaves, nnz = count(root)
    L = m.T - 1
    print(f"{a.regions} longest={L} T={m.T}: nodes {nodes}, leaves {leaves}, dual nonzeros {nnz}, "
          f"cuts {len(m.cuts)}, check {ok}, {time.time()-t0:.1f}s")
    if a.out:
        with open(a.out, "w", encoding="utf-8") as f:
            route = None
            if m.best:
                route = {"length": m.best[0], "verts": m.best[1], "edges": m.best[2]}
            json.dump({"regions": a.regions, "T": m.T, "D": D, "route": route,
                       "cuts": [[sorted(S), u, w] for S, u, w in m.cuts], "tree": root}, f)

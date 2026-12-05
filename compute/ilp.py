"""整数計画法（PuLP + CBC）で最長の有効経路を求める。最長であることの証明はしない
（証明書は bnb.py が作る）。ここで得た経路は、上界の証明の目標値に使う。

定式化（自前）：
  x_e : 枝 e を使う。p_v : 頂点 v を通る。q_v : v が経路の端（一本道の両端、P の字の起点）。
  d_v : v が P の字の終点（次数 3）。
  deg(v) = 2 p_v - q_v + d_v,  q_v <= p_v,  d_v <= p_v,  sum q + sum d <= 2,  sum d <= 1。
  x_e <= p_v（v が e の端点）。規則の制約（選言・排他）。
  連結性は、解に別の成分が現れるたびに p_u + p_w - x(delta(S)) <= 1 を足す
  （S は成分、u は S の中、w は外）。
  注意：別の成分の閉路を x(E(S)) <= |S| - 1 で切り捨てる方法は誤り。真の最長路が
  P の字でその閉路部分を含むとき、それも排除してしまう（北海道で実際に起きた）。
"""
from __future__ import annotations

import sys
from collections import defaultdict

import pulp

from lopdata import REGIONS, groups, load
from route import is_valid, length, order


def components(net, used):
    vid = net.vid()
    adj = defaultdict(set)
    for e in used:
        a, b = vid[net.edges[e].u], vid[net.edges[e].v]
        adj[a].add(b)
        adj[b].add(a)
    seen, comps = set(), []
    for s in adj:
        if s in seen:
            continue
        stack, comp = [s], set()
        while stack:
            v = stack.pop()
            if v in comp:
                continue
            comp.add(v)
            stack.extend(adj[v] - comp)
        seen |= comp
        comps.append(comp)
    return comps


def solve(net, threads=4, log=False):
    vid = net.vid()
    V, E = range(len(net.vertices)), range(len(net.edges))
    ends = [(vid[e.u], vid[e.v]) for e in net.edges]
    inc = defaultdict(list)
    for i, (a, b) in enumerate(ends):
        inc[a].append(i)
        inc[b].append(i)
    m = pulp.LpProblem("lop", pulp.LpMaximize)
    x = [pulp.LpVariable(f"x{i}", cat="Binary") for i in E]
    p = [pulp.LpVariable(f"p{v}", cat="Binary") for v in V]
    q = [pulp.LpVariable(f"q{v}", cat="Binary") for v in V]
    d = [pulp.LpVariable(f"d{v}", cat="Binary") for v in V]
    m += pulp.lpSum(net.edges[i].w * x[i] for i in E)
    for v in V:
        m += pulp.lpSum(x[i] for i in inc[v]) == 2 * p[v] - q[v] + d[v]
        m += q[v] <= p[v]
        m += d[v] <= p[v]
    for i, (a, b) in enumerate(ends):
        m += x[i] <= p[a]
        m += x[i] <= p[b]
    m += pulp.lpSum(q) + pulp.lpSum(d) <= 2
    m += pulp.lpSum(d) <= 1
    disj, excl = groups(net)
    for plus, minus in disj.values():
        m += pulp.lpSum(x[i] for i in plus) + pulp.lpSum(1 - x[i] for i in minus) >= 1
    for star, colon in excl.values():
        big = max(1, len(colon))
        m += big * pulp.lpSum(x[i] for i in star) + pulp.lpSum(x[i] for i in colon) <= big
    rounds = 0
    while True:
        rounds += 1
        m.solve(pulp.PULP_CBC_CMD(msg=log, threads=threads, gapRel=0, gapAbs=0))
        if pulp.LpStatus[m.status] != "Optimal":
            raise RuntimeError(pulp.LpStatus[m.status])
        used = [i for i in E if x[i].value() > 0.5]
        comps = components(net, used)
        if len(comps) == 1:
            break
        for k, c in enumerate(comps):
            u = next(iter(c))
            w = next(iter(comps[(k + 1) % len(comps)]))
            cross = [i for i in E if (ends[i][0] in c) != (ends[i][1] in c)]
            m += p[u] + p[w] - pulp.lpSum(x[i] for i in cross) <= 1
        print(f"  round {rounds}: {len(comps)} components, adding cuts", file=sys.stderr)
    verts, edges = order(net, used)
    assert is_valid(net, verts, edges), "ILP solution failed the validity check"
    return verts, edges, length(net, edges)


if __name__ == "__main__":
    regions = sys.argv[1:] or REGIONS
    net = load(regions)
    verts, edges, L = solve(net)
    print(regions, "length (0.1km):", L)
    print(" -> ".join(net.vertices[v] for v in verts))

"""片道経路の判定（Lean の仕様と同じ定義）と、枝集合から経路を組み立てる処理。

経路は、頂点の列 v0..vk と枝の列 e1..ek（k >= 1）で、各 e_i は v_{i-1} と v_i を結ぶ。
有効であるとは：
  1. 枝はすべて異なる。
  2. v0..v_{k-1} はすべて異なる。
  3. vk は v1..v_{k-1} のどれとも異なるか、または v_i（i <= k-2）に等しい。
     （言い換え：最後の頂点だけが、それより2つ以上前の頂点に戻ってよい。
      v0 に戻るのが環状、それ以外に戻るのが P の字。）
  4. 規則の制約（選言制約・排他制約）を満たす。
条件 3 は、v_k = v_{k-1} が枝の両端が異なることから起こらないので、
「v0..v_{k-1} が異なる」だけで十分（v_k はどこに戻ってもよい）。
"""
from __future__ import annotations

from collections import defaultdict

from lopdata import Net, groups


def rules_ok(net: Net, used: set[int]) -> bool:
    disj, excl = groups(net)
    for plus, minus in disj.values():
        if not (any(i in used for i in plus) or any(i not in used for i in minus)):
            return False
    for star, colon in excl.values():
        s = sum(1 for i in star if i in used)
        if s > 1 or (s >= 1 and any(i in used for i in colon)):
            return False
    return True


def is_valid(net: Net, verts: list[int], edges: list[int]) -> bool:
    vid = net.vid()
    k = len(edges)
    if k < 1 or len(verts) != k + 1:
        return False
    if len(set(edges)) != k:
        return False
    if len(set(verts[:k])) != k:
        return False
    for i, e in enumerate(edges):
        a, b = vid[net.edges[e].u], vid[net.edges[e].v]
        if {a, b} != {verts[i], verts[i + 1]}:
            return False
    return rules_ok(net, set(edges))


def length(net: Net, edges) -> int:
    return sum(net.edges[e].w for e in edges)


def order(net: Net, used: list[int]) -> tuple[list[int], list[int]]:
    """枝集合（連結な道・閉路・P の字）を経路の列に並べる。"""
    vid = net.vid()
    inc = defaultdict(list)
    for e in used:
        a, b = vid[net.edges[e].u], vid[net.edges[e].v]
        inc[a].append(e)
        inc[b].append(e)
    deg = {v: len(es) for v, es in inc.items()}
    ones = [v for v, d in deg.items() if d == 1]
    threes = [v for v, d in deg.items() if d == 3]
    if any(d > 3 for d in deg.values()) or len(threes) > 1:
        raise ValueError("not a route shape")
    start = ones[0] if ones else next(iter(inc))
    if threes and not ones:
        raise ValueError("deg-3 vertex without tail")
    verts, edges, left = [start], [], set(used)
    cur = start
    while left:
        cand = [e for e in inc[cur] if e in left]
        if not cand:
            break
        e = cand[0]
        left.discard(e)
        a, b = vid[net.edges[e].u], vid[net.edges[e].v]
        cur = b if a == cur else a
        edges.append(e)
        verts.append(cur)
    if left:
        raise ValueError("disconnected")
    return verts, edges

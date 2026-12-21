#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Ford-Fulkerson Max-Flow Min-Cut & Integrality Theorem (1956)."""
from collections import deque
import json


def ford_fulkerson(n, cap, s, t):
    f = [[0] * n for _ in range(n)]
    while True:
        parent = [-1] * n
        parent[s] = s
        q = deque([s])
        while q and parent[t] == -1:
            u = q.popleft()
            for v in range(n):
                if parent[v] == -1 and f[u][v] < cap[u][v]:
                    parent[v] = u
                    q.append(v)
        if parent[t] == -1:
            break
        # Find bottleneck along augmenting path
        v = t
        inc = 10 ** 18
        while v != s:
            u = parent[v]
            inc = min(inc, cap[u][v] - f[u][v])
            v = u
        v = t
        while v != s:
            u = parent[v]
            f[u][v] += inc
            f[v][u] -= inc
            v = u
    # Verify skew-symmetry, capacity, conservation, and min-cut equality
    for u in range(n):
        for v in range(n):
            assert f[u][v] == -f[v][u]
            assert f[u][v] <= cap[u][v]
        if u != s and u != t:
            assert sum(f[u]) == 0
    val = sum(f[s])
    # Residual reachable set S
    R = {u for u in range(n) if parent[u] != -1}
    assert s in R and t not in R
    cut_cap = sum(cap[u][v] for u in R for v in range(n) if v not in R)
    assert val == cut_cap
    # Exhaustive check over ALL s-t cuts for small n <= 10
    min_cut = min(
        sum(cap[u][v] for u in range(n) if (mask >> u) & 1 for v in range(n) if not ((mask >> v) & 1))
        for mask in range(1 << n)
        if ((mask >> s) & 1) and not ((mask >> t) & 1)
    )
    assert val == min_cut
    return val


def main():
    networks = []
    # 1. Classic CLRS 6-node network (max flow = 23)
    c1 = [[0] * 6 for _ in range(6)]
    for u, v, w in [(0,1,16),(0,2,13),(1,2,10),(2,1,4),(1,3,12),(3,2,9),(2,4,14),(4,3,7),(3,5,20),(4,5,4)]:
        c1[u][v] = w
    networks.append(("clrs_6", 6, c1, 0, 5, 23))
    # 2. Braess-style diamond with backward flow cancellation (max flow = 19)
    c2 = [[0] * 4 for _ in range(4)]
    for u, v, w in [(0,1,10),(0,2,10),(1,2,1),(1,3,9),(2,3,10)]:
        c2[u][v] = w
    networks.append(("diamond_4", 4, c2, 0, 3, 19))
    # 3. Bipartite unit-capacity network (max flow = max matching = 4)
    c3 = [[0] * 10 for _ in range(10)]
    for i in range(1, 5):
        c3[0][i] = 1
        c3[i + 4][9] = 1
    for u, v in [(1,5),(1,6),(2,6),(2,7),(3,5),(3,8),(4,7),(4,8)]:
        c3[u][v] = 1
    networks.append(("bipartite_10", 10, c3, 0, 9, 4))
    # 4. Layered 7-node network with antiparallel edges (max flow = 15)
    c4 = [[0] * 7 for _ in range(7)]
    for u, v, w in [(0,1,10),(0,2,8),(1,3,5),(1,4,7),(2,3,6),(2,4,4),(3,4,3),(4,3,2),(3,5,8),(4,5,7),(5,6,15)]:
        c4[u][v] = w
    networks.append(("layered_7", 7, c4, 0, 6, 15))

    max_flows = {}
    for name, n, cap, s, t, expected in networks:
        val = ford_fulkerson(n, cap, s, t)
        assert val == expected
        max_flows[name] = val
    out = {
        "networks_verified": len(networks),
        "exact_max_flows": max_flows,
        "all_exhaustive_min_cut_matched": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

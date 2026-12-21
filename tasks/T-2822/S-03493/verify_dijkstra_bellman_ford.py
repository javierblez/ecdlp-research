#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Bellman-Ford (1958) & Dijkstra's Algorithm (1959) Shortest-Path Optimality."""
import heapq
import json


def bellman_ford(n, edges, s):
    INF = 10 ** 18
    d = [INF] * n
    d[s] = 0
    for _ in range(n):
        nd = list(d)
        for u, v, w in edges:
            if d[u] + w < nd[v]:
                nd[v] = d[u] + w
        d = nd
    # Check fixed point & triangle inequality
    for u, v, w in edges:
        assert d[v] <= d[u] + w
    return d


def dijkstra(n, edges, s):
    INF = 10 ** 18
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        adj[u].append((v, w))
    d = [INF] * n
    d[s] = 0
    settled = set()
    pq = [(0, s)]
    while pq:
        du, u = heapq.heappop(pq)
        if u in settled:
            continue
        settled.add(u)
        for v, w in adj[u]:
            if du + w < d[v]:
                d[v] = du + w
                heapq.heappush(pq, (d[v], v))
    return d


def main():
    graphs = [
        ("clrs_5", 5, [(0,1,10),(0,3,5),(1,2,1),(1,3,2),(2,4,4),(3,1,3),(3,2,9),(3,4,2),(4,0,7),(4,2,6)], 0, [0, 8, 9, 5, 7]),
        ("diamond_6", 6, [(0,1,2),(0,2,5),(1,2,1),(1,3,4),(2,3,1),(2,4,7),(3,4,3),(3,5,6),(4,5,1)], 0, [0, 2, 3, 4, 7, 8]),
        ("cycle_7", 7, [(0,1,3),(1,2,2),(2,3,4),(3,4,1),(4,5,5),(5,6,2),(6,0,1),(0,3,10),(1,4,8),(2,6,11)], 0, [0, 3, 5, 9, 10, 15, 16]),
    ]
    verified = 0
    for name, n, edges, s, expected in graphs:
        d_bf = bellman_ford(n, edges, s)
        d_dj = dijkstra(n, edges, s)
        assert d_bf == d_dj == expected
        verified += 1
    out = {
        "graphs_verified": verified,
        "bf_equals_dijkstra_all": True,
        "triangle_optimality_all": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Greedy Coloring chi(G) <= Delta(G) + 1, Handshaking Parity, & Trees."""
import json


def greedy_color(n, adj):
    color = [-1] * n
    for u in range(n):
        used = {color[v] for v in adj[u] if color[v] != -1}
        c = 0
        while c in used:
            c += 1
        color[u] = c
    return color


def main():
    graphs = [
        ("K5", 5, [(i, j) for i in range(5) for j in range(i + 1, 5)], False),
        ("C7", 7, [(i, (i + 1) % 7) for i in range(7)], False),
        ("Petersen", 10, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 7), (7, 9), (9, 6), (6, 8), (8, 5), (0, 5), (1, 6), (2, 7), (3, 8), (4, 9)], False),
        ("Tree_8", 8, [(0, 1), (0, 2), (1, 3), (1, 4), (2, 5), (5, 6), (5, 7)], True),
        ("Star_7", 7, [(0, i) for i in range(1, 7)], True),
    ]
    checked = 0
    trees_checked = 0
    for name, n, edges, is_tree in graphs:
        adj = [set() for _ in range(n)]
        for u, v in edges:
            adj[u].add(v)
            adj[v].add(u)
        degs = [len(adj[u]) for u in range(n)]
        Delta = max(degs)
        # Handshaking & even odd-degree count
        assert sum(degs) == 2 * len(edges)
        assert sum(1 for d in degs if d % 2 == 1) % 2 == 0
        # Greedy coloring <= Delta + 1
        col = greedy_color(n, adj)
        assert max(col) + 1 <= Delta + 1
        for u, v in edges:
            assert col[u] != col[v]
        if is_tree:
            assert len(edges) + 1 == n
            trees_checked += 1
        checked += 1
    out = {
        "graphs_verified": checked,
        "trees_verified": trees_checked,
        "all_greedy_within_delta_plus_1": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

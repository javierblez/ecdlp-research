#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Konig's Bipartite Min-Vertex-Cover / Max-Matching Theorem (1931)."""
import itertools
import json


def max_matching_size(m, n, adj):
    match_r = [-1] * n

    def dfs(u, seen):
        for v in adj[u]:
            if seen[v]:
                continue
            seen[v] = True
            if match_r[v] == -1 or dfs(match_r[v], seen):
                match_r[v] = u
                return True
        return False

    res = 0
    for u in range(m):
        if dfs(u, [False] * n):
            res += 1
    return res


def min_vertex_cover_size(m, n, adj):
    best = m + n
    for lmask in range(1 << m):
        L_size = lmask.bit_count()
        if L_size >= best:
            continue
        R_needed = set()
        for u in range(m):
            if not ((lmask >> u) & 1):
                R_needed.update(adj[u])
        if L_size + len(R_needed) < best:
            best = L_size + len(R_needed)
    return best


def main():
    graphs = [
        ("K33_minus_M", 3, 3, [[1, 2], [0, 2], [0, 1]]),
        ("path_6", 3, 3, [[0], [0, 1], [1, 2]]),
        ("star_like_4x5", 4, 5, [[0, 1, 2], [0, 3], [0, 4], [1, 2]]),
        ("sparse_5x5", 5, 5, [[0, 1], [1, 2], [2, 3], [0, 2], [3, 4]]),
        ("asymmetric_6x4", 6, 4, [[0, 1], [1], [1, 2], [2, 3], [0, 3], [3]]),
        ("disconnected_6x6", 6, 6, [[0, 1], [0, 1], [2], [3, 4], [4, 5], [3, 5]]),
    ]
    summary = {}
    for name, m, n, adj in graphs:
        nu = max_matching_size(m, n, adj)
        tau = min_vertex_cover_size(m, n, adj)
        assert nu == tau
        summary[name] = nu
    out = {
        "bipartite_graphs_verified": len(graphs),
        "konig_exact_values": summary,
        "all_nu_eq_tau": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

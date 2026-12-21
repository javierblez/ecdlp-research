#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Turan's Extremal Graph Theorem (1941) & T(n, r) sharpness."""
import itertools
import json


def turan_graph_edges(n, r):
    return [(i, j) for i in range(n) for j in range(i + 1, n) if (i % r) != (j % r)]


def has_clique(n, adj, k):
    for subset in itertools.combinations(range(n), k):
        ok = True
        for a, b in itertools.combinations(subset, 2):
            if b not in adj[a]:
                ok = False
                break
        if ok:
            return True
    return False


def main():
    turan_exact_checks = 0
    turan_clique_free_checks = 0
    for r in range(1, 7):
        for q in range(0, 7):
            n = r * q
            edges = turan_graph_edges(n, r)
            assert 2 * r * len(edges) == (r - 1) * n * n
            turan_exact_checks += 1
            if n <= 10:
                adj = [set() for _ in range(n)]
                for u, v in edges:
                    adj[u].add(v)
                    adj[v].add(u)
                assert not has_clique(n, adj, r + 1)
                turan_clique_free_checks += 1
    # Exhaustive check over all simple graphs on n=6 vertices for r=2 (K_3-free) and r=3 (K_4-free)
    n_ex = 6
    pairs = [(i, j) for i in range(n_ex) for j in range(i + 1, n_ex)]
    k3_free_max = 0
    k4_free_max = 0
    graphs_checked = 0
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n_ex)]
        m = 0
        for idx, (u, v) in enumerate(pairs):
            if (mask >> idx) & 1:
                adj[u].add(v)
                adj[v].add(u)
                m += 1
        graphs_checked += 1
        if not has_clique(n_ex, adj, 3):
            assert 2 * 2 * m <= 1 * n_ex * n_ex
            if m > k3_free_max:
                k3_free_max = m
        if not has_clique(n_ex, adj, 4):
            assert 2 * 3 * m <= 2 * n_ex * n_ex
            if m > k4_free_max:
                k4_free_max = m
    assert k3_free_max == 9
    assert k4_free_max == 12
    out = {
        "turan_exact_checks": turan_exact_checks,
        "turan_clique_free_checks": turan_clique_free_checks,
        "exhaustive_n6_graphs": graphs_checked,
        "k3_free_max_n6": k3_free_max,
        "k4_free_max_n6": k4_free_max,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

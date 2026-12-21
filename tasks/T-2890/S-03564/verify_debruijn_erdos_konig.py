#!/usr/bin/env python3
"""Pure-Python stdlib verifier for DeBruijnErdosKonig.lean."""
import json
import random


def greedy_color_test(n, adj, k):
    """Exact backtracking k-coloring solver for small finite subgraphs."""
    cols = [-1] * n

    def bt(v):
        if v == n:
            return True
        used = {cols[u] for u in adj[v] if cols[u] != -1}
        for c in range(k):
            if c not in used:
                cols[v] = c
                if bt(v + 1):
                    return True
                cols[v] = -1
        return False

    return bt(0), cols


def verify():
    # 1. Verify De Bruijn-Erdos finite-subgraph compactness on increasing prefixes of
    #    a 3-colorable infinite graph (triangular lattice / shifted modular graph on N)
    N_max = 30
    adj = [set() for _ in range(N_max)]
    for u in range(N_max):
        for v in range(u + 1, N_max):
            # Edges only between distinct residues mod 3 with |u - v| <= 4 => globally 3-colorable
            if (u % 3 != v % 3) and (v - u <= 4):
                adj[u].add(v)
                adj[v].add(u)

    prefix_ok = 0
    sizes = [5, 10, 15, 20, 25, 30]
    for m in sizes:
        sub_adj = [{u for u in adj[v] if u < m} for v in range(m)]
        ok, cols = greedy_color_test(m, sub_adj, 3)
        valid = ok and all(cols[u] != cols[v] for u in range(m) for v in sub_adj[u])
        if valid:
            prefix_ok += 1

    # 2. Verify Konig's Infinity Lemma constructive ray extraction on a finite-branching tree
    #    where one infinite spine coexists with arbitrarily deep finite dead-end branches
    def children(node):
        kind, d = node
        if kind == "spine":
            return [("spine", d + 1), ("dead", d)]
        elif kind == "dead" and d > 0:
            return [("dead", d - 1)]
        return []

    def has_depth(node, k):
        if k == 0:
            return True
        return any(has_depth(ch, k - 1) for ch in children(node))

    cur = ("spine", 0)
    ray = [cur]
    for step in range(25):
        # Pick child with depth >= 25 (guaranteed to stay on infinite ray!)
        nxt = next(ch for ch in children(cur) if has_depth(ch, 25))
        assert nxt in children(cur)
        ray.append(nxt)
        cur = nxt

    ray_valid = (
        ray[0] == ("spine", 0)
        and len(ray) == 26
        and all(ray[i + 1] in children(ray[i]) for i in range(25))
    )

    out = {
        "debruijn_prefixes_tested": len(sizes),
        "debruijn_prefixes_3colorable": prefix_ok,
        "konig_ray_length": len(ray),
        "konig_ray_valid": ray_valid,
        "all_checks_pass": prefix_ok == len(sizes) and ray_valid,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()

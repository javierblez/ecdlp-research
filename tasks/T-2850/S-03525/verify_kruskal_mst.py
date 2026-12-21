#!/usr/bin/env python3
"""Pure-Python stdlib verifier for KruskalMST.lean (1956)."""
import json
import random


def kruskal_mst(n, edges):
    """Returns (total_weight, mst_edge_set) for undirected weighted edges (u, v, w)."""
    parent = list(range(n))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    mst = set()
    total = 0.0
    for u, v, w in sorted(edges, key=lambda e: e[2]):
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            mst.add((min(u, v), max(u, v)))
            total += w
    return total, mst


def prim_mst(n, edges):
    adj = [[] for _ in range(n)]
    for u, v, w in edges:
        adj[u].append((v, w))
        adj[v].append((u, w))
    in_tree = {0}
    mst = set()
    total = 0.0
    while len(in_tree) < n:
        best = None
        for u in in_tree:
            for v, w in adj[u]:
                if v not in in_tree:
                    if best is None or w < best[0]:
                        best = (w, u, v)
        assert best is not None
        w, u, v = best
        in_tree.add(v)
        mst.add((min(u, v), max(u, v)))
        total += w
    return total, mst


def verify():
    rng = random.Random(19560201)
    trials = 30
    kruskal_equals_prim_unique = 0
    cut_property_ok = 0
    cycle_property_ok = 0

    for _ in range(trials):
        n = rng.randint(5, 10)
        # Connected random graph with strictly distinct integer weights
        edge_map = {}
        # Guarantee connected via random spanning tree first
        perm = list(range(n))
        rng.shuffle(perm)
        used_w = set()

        def next_w():
            while True:
                w = rng.randint(1, 10000)
                if w not in used_w:
                    used_w.add(w)
                    return w

        for i in range(1, n):
            u = perm[i]
            v = perm[rng.randint(0, i - 1)]
            key = (min(u, v), max(u, v))
            edge_map[key] = next_w()
        for u in range(n):
            for v in range(u + 1, n):
                if (u, v) not in edge_map and rng.random() < 0.45:
                    edge_map[(u, v)] = next_w()

        edges = [(u, v, w) for (u, v), w in edge_map.items()]
        kw, kmst = kruskal_mst(n, edges)
        pw, pmst = prim_mst(n, edges)
        if abs(kw - pw) < 1e-9 and kmst == pmst:
            kruskal_equals_prim_unique += 1

        # Cut property check on 5 random proper nonempty vertex cuts
        cuts_ok = True
        for _ in range(5):
            k = rng.randint(1, n - 1)
            S = set(rng.sample(range(n), k))
            crossing = [(u, v, w) for u, v, w in edges if (u in S) != (v in S)]
            min_e = min(crossing, key=lambda e: e[2])
            if (min(min_e[0], min_e[1]), max(min_e[0], min_e[1])) not in kmst:
                cuts_ok = False
        if cuts_ok:
            cut_property_ok += 1

        # Cycle property check: every non-MST edge is strictly heavier than every edge on its unique MST path
        tree_adj = [[] for _ in range(n)]
        for u, v in kmst:
            w = edge_map[(u, v)]
            tree_adj[u].append((v, w))
            tree_adj[v].append((u, w))

        def max_on_tree_path(src, dst):
            stack = [(src, -1, -1)]
            while stack:
                node, par, mx = stack.pop()
                if node == dst:
                    return mx
                for nxt, w in tree_adj[node]:
                    if nxt != par:
                        stack.append((nxt, node, max(mx, w)))
            raise RuntimeError("tree not connected")

        cyc_ok = True
        for (u, v), w in edge_map.items():
            if (u, v) not in kmst:
                if not (max_on_tree_path(u, v) < w):
                    cyc_ok = False
        if cyc_ok:
            cycle_property_ok += 1

    out = {
        "trials": trials,
        "kruskal_equals_prim_unique_mst": kruskal_equals_prim_unique,
        "cut_property_ok": cut_property_ok,
        "cycle_property_ok": cycle_property_ok,
        "all_checks_pass": (
            kruskal_equals_prim_unique == trials
            and cut_property_ok == trials
            and cycle_property_ok == trials
        ),
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()

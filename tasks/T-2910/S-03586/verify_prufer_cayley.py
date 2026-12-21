#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for Prufer Code Bijection & Cayley's Tree Formula."""
import hashlib
import itertools
import json
import pathlib
import sys


def prufer_decode(n: int, code: tuple[int, ...]) -> frozenset[tuple[int, int]]:
    assert len(code) == n - 2
    deg = [1] * n
    for x in code:
        deg[x] += 1
    edges = []
    for p in code:
        leaf = next(v for v in range(n) if deg[v] == 1)
        edges.append((min(leaf, p), max(leaf, p)))
        deg[leaf] -= 1
        deg[p] -= 1
    rem = [v for v in range(n) if deg[v] == 1]
    assert len(rem) == 2
    edges.append((min(rem[0], rem[1]), max(rem[0], rem[1])))
    return frozenset(edges)


def prufer_encode(n: int, edges: frozenset[tuple[int, int]]) -> tuple[int, ...]:
    adj = {v: set() for v in range(n)}
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    code = []
    for _ in range(n - 2):
        leaf = min(v for v, nb in adj.items() if len(nb) == 1)
        p = next(iter(adj[leaf]))
        code.append(p)
        adj[p].remove(leaf)
        del adj[leaf]
    return tuple(code)


def is_tree(n: int, edges: frozenset[tuple[int, int]]) -> bool:
    if len(edges) != n - 1:
        return False
    adj = {v: [] for v in range(n)}
    for u, v in edges:
        if u == v:
            return False
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return len(seen) == n


def main():
    here = pathlib.Path(__file__).resolve().parent
    lean_file = here / "PruferCayley.lean"
    lean_sha256 = hashlib.sha256(lean_file.read_text(encoding="utf-8").encode("utf-8")).hexdigest()

    cayley_counts = {}
    degree_formula_checks = 0
    for n in range(2, 7):
        all_codes = list(itertools.product(range(n), repeat=n - 2))
        trees = set()
        for code in all_codes:
            edges = prufer_decode(n, code)
            assert is_tree(n, edges)
            assert prufer_encode(n, edges) == code
            # Check Prufer degree formula deg(v) = 1 + count(v)
            deg = [0] * n
            for u, v in edges:
                deg[u] += 1
                deg[v] += 1
            for v in range(n):
                assert deg[v] == 1 + code.count(v)
            degree_formula_checks += n
            trees.add(edges)
        assert len(trees) == n ** (n - 2)
        # For n <= 5, also exhaustively enumerate ALL (n-1)-edge subsets of K_n!
        if n <= 5:
            all_edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
            brute = {frozenset(es) for es in itertools.combinations(all_edges, n - 1) if is_tree(n, frozenset(es))}
            assert brute == trees
        cayley_counts[str(n)] = len(trees)

    out = {
        "all_checks_pass": True,
        "cayley_counts": cayley_counts,
        "degree_formula_vertex_checks": degree_formula_checks,
        "exhaustive_subset_match_up_to_n": 5,
        "lean_file": "PruferCayley.lean",
        "lean_sha256": lean_sha256,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    sys.exit(main())

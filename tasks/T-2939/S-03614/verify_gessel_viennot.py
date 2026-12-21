#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for the Lindstrom-Gessel-Viennot Lemma (1973/1985)."""
import hashlib
import itertools
import json
import pathlib
import random
import sys


def det_exact(M: list[list[int]]) -> int:
    n = len(M)
    total = 0
    for perm in itertools.permutations(range(n)):
        # Compute sign via inversion count
        inv = sum(1 for i in range(n) for j in range(i + 1, n) if perm[i] > perm[j])
        sgn = -1 if (inv % 2 == 1) else 1
        prod = 1
        for i in range(n):
            prod *= M[i][perm[i]]
        total += sgn * prod
    return total


def all_paths(adj: dict[int, list[tuple[int, int]]], a: int, b: int):
    res = []

    def dfs(u, path, w):
        if u == b:
            res.append((tuple(path), w))
        for v, wt in adj.get(u, []):
            path.append(v)
            dfs(v, path, w * wt)
            path.pop()

    dfs(a, [a], 1)
    return res


def verify_lgv_instance(n_verts: int, edges: list[tuple[int, int, int]], A: list[int], B: list[int]):
    adj = {u: [] for u in range(n_verts)}
    for u, v, wt in edges:
        assert u < v  # strict topological rank
        adj[u].append((v, wt))
    k = len(A)
    paths_table = [[all_paths(adj, A[i], B[j]) for j in range(k)] for i in range(k)]
    M = [[sum(w for _, w in paths_table[i][j]) for j in range(k)] for i in range(k)]
    lhs = det_exact(M)

    rhs = 0
    disj_count = 0
    inter_count = 0
    for perm in itertools.permutations(range(k)):
        inv = sum(1 for i in range(k) for j in range(i + 1, k) if perm[i] > perm[j])
        sgn = -1 if (inv % 2 == 1) else 1
        for tup in itertools.product(*(paths_table[i][perm[i]] for i in range(k))):
            seen = set()
            ok = True
            wt = 1
            for p, pw in tup:
                wt *= pw
                for v in p:
                    if v in seen:
                        ok = False
                    seen.add(v)
            if ok:
                rhs += sgn * wt
                disj_count += 1
            else:
                inter_count += 1
    assert lhs == rhs, f"LGV mismatch: det={lhs} vs disjoint={rhs}"
    return lhs, disj_count, inter_count


def main():
    here = pathlib.Path(__file__).resolve().parent
    lean_file = here / "GesselViennot.lean"
    lean_sha256 = hashlib.sha256(lean_file.read_text(encoding="utf-8").encode("utf-8")).hexdigest()

    rng = random.Random(1985)
    dags_tested = 0
    total_disjoint_systems = 0
    total_intersecting_cancelled = 0

    # Test 25 random weighted DAGs (k = 2, 3, 4) with positive & negative integer edge weights
    for trial in range(25):
        n_verts = 8 if trial < 15 else 9
        k = 2 if trial < 8 else (3 if trial < 20 else 4)
        edges = []
        for u in range(n_verts):
            for v in range(u + 1, min(n_verts, u + 4)):
                if rng.random() < 0.6:
                    edges.append((u, v, rng.choice([-3, -2, -1, 1, 2, 3])))
        A = list(range(k))
        B = list(range(n_verts - k, n_verts))
        _, dc, ic = verify_lgv_instance(n_verts, edges, A, B)
        dags_tested += 1
        total_disjoint_systems += dc
        total_intersecting_cancelled += ic

    # Classic Binomial Matrix Determinant (non-intersecting lattice paths -> det = 1)
    # 3x3 Pascal grid (x, y) in [0..2]x[0..2], A = [(0,0), (1,0), (2,0)], B = [(0,2), (1,2), (2,2)]
    grid_edges = []
    def idx(x, y):
        return 3 * (x + y) + x  # strictly increasing in x + y!
    pts = sorted([(x, y) for x in range(3) for y in range(3)], key=lambda p: (p[0] + p[1], p[0]))
    id_of = {p: i for i, p in enumerate(pts)}
    for x, y in pts:
        if x + 1 < 3:
            grid_edges.append((id_of[(x, y)], id_of[(x + 1, y)], 1))
        if y + 1 < 3:
            grid_edges.append((id_of[(x, y)], id_of[(x, y + 1)], 1))
    det_grid, dc_grid, _ = verify_lgv_instance(
        len(pts), grid_edges,
        [id_of[(0, 0)], id_of[(0, 1)], id_of[(0, 2)]],
        [id_of[(2, 0)], id_of[(2, 1)], id_of[(2, 2)]],
    )
    assert det_grid == 1 and dc_grid == 1

    out = {
        "all_checks_pass": True,
        "dags_tested": dags_tested + 1,
        "grid_3x3_det": det_grid,
        "lean_file": "GesselViennot.lean",
        "lean_sha256": lean_sha256,
        "total_disjoint_systems": total_disjoint_systems + dc_grid,
        "total_intersecting_cancelled": total_intersecting_cancelled,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    sys.exit(main())

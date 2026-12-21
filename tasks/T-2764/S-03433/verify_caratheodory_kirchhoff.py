#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Caratheodory's Theorem (1907) & Kirchhoff Graph Laplacian."""
from fractions import Fraction
import json


def solve_nullspace_vector(rows):
    m = len(rows)
    n = len(rows[0])
    M = [[Fraction(x) for x in r] for r in rows]
    pivots = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(n)]
        pivots.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivots}
    free_col = next(c for c in range(n) if c not in piv_cols)
    vec = [Fraction(0)] * n
    vec[free_col] = Fraction(1)
    for rr, cc in pivots:
        vec[cc] = -M[rr][free_col]
    return vec


def caratheodory_reduce(points, weights):
    pts = [[Fraction(x) for x in pt] for pt in points]
    w = [Fraction(x) for x in weights]
    d = len(pts[0])
    target = [sum(w[i] * pts[i][j] for i in range(len(pts))) for j in range(d)]
    while len(pts) > d + 1:
        rows = [[pts[i][j] for i in range(len(pts))] for j in range(d)] + [[1] * len(pts)]
        c = solve_nullspace_vector(rows)
        pos_idx = [i for i, ci in enumerate(c) if ci > 0]
        if not pos_idx:
            c = [-ci for ci in c]
            pos_idx = [i for i, ci in enumerate(c) if ci > 0]
        pivot = min(pos_idx, key=lambda i: w[i] / c[i])
        t = w[pivot] / c[pivot]
        w = [w[i] - t * c[i] for i in range(len(pts))]
        pts = [pts[i] for i in range(len(pts)) if w[i] > 0]
        w = [wi for wi in w if wi > 0]
    assert len(pts) <= d + 1
    assert sum(w) == 1 and all(wi > 0 for wi in w)
    rec = [sum(w[i] * pts[i][j] for i in range(len(pts))) for j in range(d)]
    assert rec == target
    return len(pts)


def verify_laplacian(n, edges, v):
    L = [[0] * n for _ in range(n)]
    for u, w in edges:
        L[u][u] += 1
        L[w][w] += 1
        L[u][w] -= 1
        L[w][u] -= 1
    Lv = [sum(L[i][j] * v[j] for j in range(n)) for i in range(n)]
    quad = sum(v[i] * Lv[i] for i in range(n))
    edge_energy = sum((v[u] - v[w]) ** 2 for u, w in edges)
    assert quad == edge_energy
    assert quad >= 0
    # Constant vector lies in kernel
    const_L = [sum(L[i][j] * 7 for j in range(n)) for i in range(n)]
    assert all(x == 0 for x in const_L)
    return quad


def main():
    # Caratheodory exact reductions in R^2 (6->3, 5->3) and R^3 (6->4)
    c_cases = [
        ([[0, 0], [4, 0], [5, 2], [3, 5], [0, 4], [1, 1]], [Fraction(1, 6)] * 6),
        ([[0, 0], [3, 0], [3, 3], [0, 3], [2, 1]], [Fraction(1, 5)] * 5),
        ([[0, 0, 0], [2, 0, 0], [0, 2, 0], [0, 0, 2], [2, 2, 0], [1, 1, 2]], [Fraction(1, 6)] * 6),
    ]
    reduced_sizes = [caratheodory_reduce(pts, w) for pts, w in c_cases]
    # Kirchhoff Laplacian Dirichlet energy checks on K_4, C_5, Petersen-like 6-cycle+chords
    lap_cases = [
        (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], [1, -2, 3, 5]),
        (5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)], [2, 4, 1, -3, 0]),
        (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0), (0, 3), (1, 4)], [3, 3, 3, 3, 3, 3]),
    ]
    energies = [verify_laplacian(n, e, v) for n, e, v in lap_cases]
    assert energies[2] == 0
    out = {
        "caratheodory_cases": len(c_cases),
        "reduced_support_sizes": reduced_sizes,
        "laplacian_cases": len(lap_cases),
        "dirichlet_energies": energies,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

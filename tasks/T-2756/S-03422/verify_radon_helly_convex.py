#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Radon's Partition Theorem (1921) & Helly's Theorem (1923)."""
from fractions import Fraction
import itertools
import json


def solve_nullspace_vector(rows):
    """Exact Gaussian elimination over Q to find a nonzero vector in the nullspace of an m x (m+1) matrix."""
    m = len(rows)
    n = len(rows[0])
    M = [[Fraction(x) for x in r] for r in rows]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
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


def radon_point(points):
    d = len(points[0])
    assert len(points) == d + 2
    rows = [[points[i][j] for i in range(d + 2)] for j in range(d)] + [[1] * (d + 2)]
    c = solve_nullspace_vector(rows)
    assert any(x != 0 for x in c)
    assert sum(c) == 0
    I = [i for i, ci in enumerate(c) if ci > 0]
    J = [i for i, ci in enumerate(c) if ci <= 0]
    assert I and J
    S = sum(c[i] for i in I)
    pI = [sum(c[i] * Fraction(points[i][j]) for i in I) / S for j in range(d)]
    pJ = [sum((-c[i]) * Fraction(points[i][j]) for i in J) / S for j in range(d)]
    assert pI == pJ
    return I, J, pI


def main():
    # Radon checks in R^1, R^2, R^3
    radon_cases = [
        [[0], [2], [5]],
        [[0, 0], [4, 0], [0, 4], [1, 1]],
        [[0, 0], [3, 1], [1, 3], [4, 4]],
        [[0, 0, 0], [2, 0, 0], [0, 2, 0], [0, 0, 2], [1, 1, 1]],
        [[1, 2, 3], [4, 1, 0], [0, 5, 2], [3, 3, 4], [2, 2, 1]],
    ]
    for pts in radon_cases:
        radon_point(pts)
    # Helly check in R^2 on 6 axis-aligned boxes (every 3 intersect -> all 6 intersect)
    boxes = [
        (0, 5, 0, 5),
        (1, 6, 1, 6),
        (2, 7, -1, 4),
        (-2, 4, 2, 8),
        (2, 5, 2, 4),
        (0, 3, 1, 3),
    ]
    for triple in itertools.combinations(boxes, 3):
        lx = max(b[0] for b in triple)
        ux = min(b[1] for b in triple)
        ly = max(b[2] for b in triple)
        uy = min(b[3] for b in triple)
        assert lx <= ux and ly <= uy
    glx = max(b[0] for b in boxes)
    gux = min(b[1] for b in boxes)
    gly = max(b[2] for b in boxes)
    guy = min(b[3] for b in boxes)
    assert glx <= gux and gly <= guy
    # Helly check in R^1 on 7 intervals (every 2 intersect -> all 7 intersect)
    intervals = [(0, 4), (1, 5), (2, 8), (-3, 3), (2, 4), (1, 6), (0, 3)]
    for pair in itertools.combinations(intervals, 2):
        assert max(pair[0][0], pair[1][0]) <= min(pair[0][1], pair[1][1])
    assert max(a for a, _ in intervals) <= min(b for _, b in intervals)
    out = {
        "radon_exact_Q_cases": len(radon_cases),
        "helly_r2_boxes": len(boxes),
        "helly_r1_intervals": len(intervals),
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

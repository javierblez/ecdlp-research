#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Gershgorin Circle, Schur Complement, & LYM/Sperner."""
from fractions import Fraction
import itertools
import json
import math
import time


def verify_gershgorin():
    # Symmetric 3x3 matrix with known exact rational eigenvalues:
    # M = [[4, 1, 0], [1, 4, 1], [0, 1, 4]] -> eigenvalues 4, 4+sqrt(2), 4-sqrt(2)
    M = [[4.0, 1.0, 0.0], [1.0, 4.0, 1.0], [0.0, 1.0, 4.0]]
    eigs = [4.0, 4.0 + math.sqrt(2.0), 4.0 - math.sqrt(2.0)]
    for lam in eigs:
        assert any(
            abs(lam - M[i][i]) <= sum(abs(M[i][j]) for j in range(3) if j != i) + 1e-12
            for i in range(3)
        )
    # 2x2 non-symmetric matrix [[10, -2], [1, 7]] -> char poly lam^2 - 17 lam + 72 = (lam-8)(lam-9)
    M2 = [[10.0, -2.0], [1.0, 7.0]]
    for lam in (8.0, 9.0):
        assert any(
            abs(lam - M2[i][i]) <= sum(abs(M2[i][j]) for j in range(2) if j != i) + 1e-12
            for i in range(2)
        )
    return 5


def det_nxn(mat):
    n = len(mat)
    if n == 1:
        return mat[0][0]
    if n == 2:
        return mat[0][0] * mat[1][1] - mat[0][1] * mat[1][0]
    total = Fraction(0)
    for c in range(n):
        minor = [[mat[r][j] for j in range(n) if j != c] for r in range(1, n)]
        sign = 1 if c % 2 == 0 else -1
        total += sign * mat[0][c] * det_nxn(minor)
    return total


def verify_schur_complement():
    # 4x4 block matrix [A B; C D] over Q with invertible 2x2 A and D
    A = [[Fraction(3), Fraction(1)], [Fraction(2), Fraction(5)]]
    B = [[Fraction(1), Fraction(-2)], [Fraction(4), Fraction(3)]]
    C = [[Fraction(-1), Fraction(2)], [Fraction(3), Fraction(1)]]
    D = [[Fraction(7), Fraction(2)], [Fraction(1), Fraction(4)]]
    M = [A[0] + B[0], A[1] + B[1], C[0] + D[0], C[1] + D[1]]
    detM = det_nxn(M)
    detA = det_nxn(A)
    invA = [[A[1][1] / detA, -A[0][1] / detA], [-A[1][0] / detA, A[0][0] / detA]]
    def mm(X, Y):
        return [[sum(X[i][k] * Y[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    CAB = mm(mm(C, invA), B)
    S_A = [[D[i][j] - CAB[i][j] for j in range(2)] for i in range(2)]
    assert detM == detA * det_nxn(S_A)

    detD = det_nxn(D)
    invD = [[D[1][1] / detD, -D[0][1] / detD], [-D[1][0] / detD, D[0][0] / detD]]
    BDC = mm(mm(B, invD), C)
    S_D = [[A[i][j] - BDC[i][j] for j in range(2)] for i in range(2)]
    assert detM == detD * det_nxn(S_D)
    return 2


def verify_lym_sperner():
    checked = 0
    for n in (4, 5, 6):
        # Maximal middle-layer antichain achieves exact LYM equality = 1 and Sperner bound C(n, n//2)
        mid = list(itertools.combinations(range(n), n // 2))
        lym_sum = sum(Fraction(1, math.comb(n, len(A))) for A in mid)
        assert lym_sum == 1 and len(mid) == math.comb(n, n // 2)
        checked += 1
        # Mixed-size antichain: {0} plus all 2-subsets not containing 0
        mixed = [(0,)] + list(itertools.combinations(range(1, n), 2))
        for i in range(len(mixed)):
            for j in range(len(mixed)):
                if i != j:
                    assert not set(mixed[i]).issubset(set(mixed[j]))
        lym_mixed = sum(Fraction(1, math.comb(n, len(A))) for A in mixed)
        assert lym_mixed <= 1 and len(mixed) <= math.comb(n, n // 2)
        checked += 1
    return checked


def main():
    t0 = time.perf_counter()
    g = verify_gershgorin()
    s = verify_schur_complement()
    l = verify_lym_sperner()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "gershgorin_checks": g,
        "schur_checks": s,
        "lym_sperner_checks": l,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()

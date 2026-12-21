#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Hadamard's Determinant Inequality (1893) & PSD Schur Bound."""
import json
import math
import random


def det(M):
    n = len(M)
    A = [[float(x) for x in row] for row in M]
    d = 1.0
    for c in range(n):
        piv = max(range(c, n), key=lambda r: abs(A[r][c]))
        if abs(A[piv][c]) < 1e-13:
            return 0.0
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        pv = A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / pv
            for j in range(c, n):
                A[r][j] -= f * A[c][j]
    return d


def hadamard_matrix(k):
    """Sylvester Hadamard 2^k x 2^k matrix achieving EXACT equality |det H|^2 = n^n."""
    n = 1 << k
    return [[1 if ((i & j).bit_count() % 2 == 0) else -1 for j in range(n)] for i in range(n)]


def main():
    rng = random.Random(18932026)
    general_checks = 0
    for n in [2, 3, 4, 5, 6]:
        for _ in range(15):
            A = [[rng.uniform(-2.0, 2.0) for _ in range(n)] for _ in range(n)]
            dA = det(A)
            rhs = 1.0
            for row in A:
                rhs *= sum(x * x for x in row)
            assert dA * dA <= rhs + 1e-9
            # PSD Gram matrix G = A * A^T
            G = [[sum(A[i][k] * A[j][k] for k in range(n)) for j in range(n)] for i in range(n)]
            dG = det(G)
            prod_diag = 1.0
            for i in range(n):
                prod_diag *= G[i][i]
            assert abs(dG - dA * dA) <= 1e-7 * max(1.0, abs(dG))
            assert dG <= prod_diag + 1e-8 * max(1.0, prod_diag)
            general_checks += 1
    # Exact tightness via Sylvester-Hadamard matrices H_2, H_4, H_8 (|det H_n|^2 = n^n)
    tight_checks = 0
    for k in [1, 2, 3]:
        H = hadamard_matrix(k)
        n = 1 << k
        dH = det(H)
        assert abs(dH * dH - (n ** n)) < 1e-6 * (n ** n)
        tight_checks += 1
    out = {
        "random_matrix_checks": general_checks,
        "sylvester_hadamard_exact_tightness": tight_checks,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

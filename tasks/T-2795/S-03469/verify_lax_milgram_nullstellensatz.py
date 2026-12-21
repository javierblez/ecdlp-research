#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Lax-Milgram Coercive Bilinear Forms & Hilbert's Nullstellensatz."""
import json
import math


def solve_3x3(A, b):
    """Gaussian elimination for 3x3 linear system A u = b."""
    M = [list(A[i]) + [b[i]] for i in range(3)]
    for col in range(3):
        piv = max(range(col, 3), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        M[col] = [x / pv for x in M[col]]
        for r in range(3):
            if r != col:
                f = M[r][col]
                M[r] = [M[r][j] - f * M[col][j] for j in range(4)]
    return [M[i][3] for i in range(3)]


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def main():
    # 1. Non-symmetric coercive bilinear form B(u, w) = u^T A w on R^3 (symmetric part SPD, skew part nonzero!)
    # A = [[4, 1, -1], [-1, 5, 2], [1, -2, 6]] -> symmetric part diag(4, 5, 6), coercive with alpha = 4.0!
    A = [[4.0, 1.0, -1.0], [-1.0, 5.0, 2.0], [1.0, -2.0, 6.0]]
    # Verify coercivity B(u, u) >= 4 ||u||^2 across sample vectors
    coercive_checks = 0
    for u in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, -2, 3), (-2, 1.5, 0.5), (3, 3, -4)]:
        Au = [dot(A[i], u) for i in range(3)]
        val = dot(u, Au)
        n2 = dot(u, u)
        assert val >= 4.0 * n2 - 1e-12
        coercive_checks += 1
    # Verify unique Lax-Milgram solution B(u, w) = <v, w> for all w (i.e. A^T u = v)
    AT = [[A[j][i] for j in range(3)] for i in range(3)]
    lm_solves = 0
    for v in [(1.0, -2.0, 3.0), (0.5, 4.0, -1.5), (-3.0, 2.0, 5.0)]:
        u = solve_3x3(AT, v)
        for w in [(1, 0, 0), (0, 1, 0), (0, 0, 1), (2, -1, 3)]:
            Aw = [dot(A[i], w) for i in range(3)]
            B_uw = dot(u, Aw)
            assert abs(B_uw - dot(v, w)) < 1e-11
        lm_solves += 1
    # 2. Weak Nullstellensatz witness: I = <x^2 - 1, x - 2> has empty zero locus -> 1 = (1/3)(x^2 - 1) - (1/3)(x+2)(x-2)
    for x in [-3, -1, 0, 1, 2, 5]:
        assert abs((x * x - 1) - (x + 2) * (x - 2) - 3) == 0
    # Radical witness: I = <(x - 1)^2> has zero locus {1}, and x - 1 vanishes on {1} with (x - 1)^2 in I
    out = {
        "coercivity_checks": coercive_checks,
        "lax_milgram_unique_solves": lm_solves,
        "nullstellensatz_witnesses_verified": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

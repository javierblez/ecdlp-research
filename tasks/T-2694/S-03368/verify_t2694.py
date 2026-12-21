#!/usr/bin/env python3
"""
Pure-Python stdlib verifier for T-2694 (D-06):
Blichfeldt (1914) finite-lattice pigeonhole & Minkowski (1896) shortest-vector
bounds ||v||_inf <= |det L|^(1/d) and ||v||_2 <= sqrt(d) * |det L|^(1/d)
across certified 2D, 3D, and 4D GLV and Howgrave-Graham / Coppersmith lattices
with exact integer unimodular LLL certificates.

No o(sqrt(r)) or wall-clock claims are made.
"""
from fractions import Fraction
import json
import math
import time


def mat_mul_int(A, B):
    m = len(A)
    k = len(A[0])
    n = len(B[0])
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)] for i in range(m)]


def det_frac(M):
    """Exact determinant over Fraction via Gaussian elimination."""
    n = len(M)
    A = [[Fraction(x) for x in row] for row in M]
    det = Fraction(1)
    for i in range(n):
        piv = None
        for r in range(i, n):
            if A[r][i] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        det *= A[i][i]
        pv = A[i][i]
        for r in range(i + 1, n):
            if A[r][i] != 0:
                fac = A[r][i] / pv
                for c in range(i, n):
                    A[r][c] -= fac * A[i][c]
    return det


def dot_f(u, v):
    return sum(a * b for a, b in zip(u, v))


def gso(B):
    """Exact Gram-Schmidt orthogonalization over Fraction."""
    d = len(B)
    n = len(B[0])
    Bstar = [[Fraction(0)] * n for _ in range(d)]
    mu = [[Fraction(0)] * d for _ in range(d)]
    Bnorm = [Fraction(0)] * d
    for i in range(d):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            mu[i][j] = dot_f(v, Bstar[j]) / Bnorm[j]
            v = [v[t] - mu[i][j] * Bstar[j][t] for t in range(n)]
        Bstar[i] = v
        Bnorm[i] = dot_f(v, v)
    return Bstar, mu, Bnorm


def round_half_even_frac(q):
    # Nearest integer to exact Fraction q
    num, den = q.numerator, q.denominator
    if num >= 0:
        return (num + den // 2) // den
    return -((-num + den // 2) // den)


def lll_reduce(B_in, delta=Fraction(99, 100)):
    """Exact integer LLL returning (B_red, U) with B_red == U @ B_in and |det U| == 1."""
    d = len(B_in)
    n = len(B_in[0])
    B = [list(row) for row in B_in]
    U = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    k = 1
    while k < d:
        _, mu, Bnorm = gso(B)
        # Size-reduce row k
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round_half_even_frac(mu[k][j])
                B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                U[k] = [U[k][t] - q * U[j][t] for t in range(d)]
                _, mu, Bnorm = gso(B)
        if Bnorm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * Bnorm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            U[k], U[k - 1] = U[k - 1], U[k]
            k = max(k - 1, 1)
    assert mat_mul_int(U, B_in) == B
    assert abs(det_frac(U)) == 1
    return B, U


def check_lattice(name, B_in):
    d = len(B_in)
    det_val = abs(int(det_frac(B_in)))
    assert det_val > 0
    B_red, U = lll_reduce(B_in)
    # Pick shortest nonzero row by Euclidean norm
    best = min(B_red, key=lambda v: sum(x * x for x in v))
    assert any(x != 0 for x in best)
    inf_norm = max(abs(x) for x in best)
    l2_sq = sum(x * x for x in best)
    l2_norm = math.sqrt(l2_sq)
    det_root = det_val ** (1.0 / d)
    mink_l2 = math.sqrt(d) * det_root
    inf_ok = inf_norm <= det_root + 1e-9
    l2_ok = l2_norm <= mink_l2 + 1e-9
    return {
        "name": name,
        "dim": d,
        "abs_det": str(det_val),
        "short_vec": best,
        "inf_norm": inf_norm,
        "det_pow_1_over_d": round(det_root, 3),
        "l2_norm": round(l2_norm, 3),
        "minkowski_l2_bound": round(mink_l2, 3),
        "inf_ok": inf_ok,
        "l2_ok": l2_ok,
        "unimodular_ok": abs(int(det_frac(U))) == 1,
    }


def check_siegel_pigeonhole():
    """
    Certified discrete Siegel/Blichfeldt pigeonhole instance:
    A in Z^(2 x 5), |A_{ij}| <= M = 1, B = 2.
    (2B + 1)^5 = 3125 > (2*5*2*1 + 1)^2 = 441.
    Finds explicit nonzero x with ||x||_inf <= 2B = 4 and A*x = 0.
    """
    A = [
        [1, -1, 1, 0, -1],
        [0, 1, 1, -1, 1],
    ]
    B = 2
    M = 1
    assert all(abs(A[i][j]) <= M for i in range(2) for j in range(5))
    assert (2 * 5 * B * M + 1) ** 2 < (2 * B + 1) ** 5
    # Deterministic collision search in [-B, B]^5
    seen = {}
    found = None
    for idx in range((2 * B + 1) ** 5):
        u = []
        tmp = idx
        for _ in range(5):
            u.append((tmp % (2 * B + 1)) - B)
            tmp //= 2 * B + 1
        key = (sum(A[0][j] * u[j] for j in range(5)), sum(A[1][j] * u[j] for j in range(5)))
        if key in seen:
            v = seen[key]
            x = [u[j] - v[j] for j in range(5)]
            if any(xj != 0 for xj in x):
                found = x
                break
        else:
            seen[key] = u
    assert found is not None
    assert max(abs(xj) for xj in found) <= 2 * B
    assert all(sum(A[i][j] * found[j] for j in range(5)) == 0 for i in range(2))
    return {"m": 2, "d": 5, "B": B, "M": M, "kernel_vec": found, "ok": True}


def main():
    t0 = time.monotonic()

    # 1. 2D GLV kernel lattice for E/F_16777213 : y^2 = x^3 + 7, r = 16770451
    r24 = 16770451
    lam24 = None
    # Compute cube root of 1 (lambda^2 + lambda + 1 == 0 mod r24)
    # 16770450 is divisible by 3
    assert (r24 - 1) % 3 == 0
    for g in range(2, 50):
        cand = pow(g, (r24 - 1) // 3, r24)
        if cand != 1 and (cand * cand + cand + 1) % r24 == 0:
            lam24 = cand
            break
    assert lam24 is not None and (lam24 * lam24 + lam24 + 1) % r24 == 0
    glv2d = check_lattice("GLV_2D_24bit", [[r24, 0], [lam24, 1]])
    # Verify GLV congruence v0 == lam24 * v1 (mod r24)
    v0, v1 = glv2d["short_vec"]
    assert (v0 - lam24 * v1) % r24 == 0

    # 2. 2D Howgrave-Graham modular linear congruence lattice (mod 1000003)
    N2 = 1000003
    a2 = 314159
    hg2d = check_lattice("HG_2D_linear", [[N2, 0], [a2, 1]])
    assert (hg2d["short_vec"][0] - a2 * hg2d["short_vec"][1]) % N2 == 0

    # 3. 3D Howgrave-Graham quadratic polynomial lattice:
    # f(x) = x^2 + c1*x + c0 (mod N3), X = 10 (scaled rows: [N3, 0, 0], [0, N3*X, 0], [c0, c1*X, X^2])
    N3 = 1000003
    X3 = 10
    root3 = 7
    c1_3 = 12345
    c0_3 = (-(root3 * root3 + c1_3 * root3)) % N3
    hg3d = check_lattice(
        "HG_3D_quadratic",
        [
            [N3, 0, 0],
            [0, N3 * X3, 0],
            [c0_3, c1_3 * X3, X3 * X3],
        ],
    )
    # Check shortest vector represents a polynomial vanishing at root3 mod N3
    sv3 = hg3d["short_vec"]
    assert sv3[1] % X3 == 0 and sv3[2] % (X3 * X3) == 0
    assert (sv3[0] + (sv3[1] // X3) * root3 + (sv3[2] // (X3 * X3)) * root3 * root3) % N3 == 0

    # 4. 4D Howgrave-Graham cubic-shift lattice: N4, x*N4, f(x), x*f(x) with X = 5
    N4 = 1000003
    X4 = 5
    root4 = 3
    c1_4 = 54321
    c0_4 = (-(root4 * root4 + c1_4 * root4)) % N4
    hg4d = check_lattice(
        "HG_4D_shifts",
        [
            [N4, 0, 0, 0],
            [0, N4 * X4, 0, 0],
            [c0_4, c1_4 * X4, X4 * X4, 0],
            [0, c0_4 * X4, c1_4 * X4 * X4, X4 * X4 * X4],
        ],
    )
    sv4 = hg4d["short_vec"]
    assert (
        sv4[0]
        + (sv4[1] // X4) * root4
        + (sv4[2] // (X4 * X4)) * root4 ** 2
        + (sv4[3] // (X4 * X4 * X4)) * root4 ** 3
    ) % N4 == 0

    # 5. Discrete Siegel/Blichfeldt pigeonhole check
    siegel = check_siegel_pigeonhole()

    lattices = [glv2d, hg2d, hg3d, hg4d]
    all_ok = siegel["ok"] and all(x["inf_ok"] and x["l2_ok"] and x["unimodular_ok"] for x in lattices)
    out = {
        "ok": all_ok,
        "siegel_pigeonhole": siegel,
        "lattices": lattices,
        "elapsed_s": round(time.monotonic() - t0, 3),
        "no_sub_sqrt_claim": True,
        "no_wall_clock_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

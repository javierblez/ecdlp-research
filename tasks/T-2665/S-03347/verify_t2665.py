#!/usr/bin/env python3
"""
Pure-Python stdlib verifier for T-2665:
Howgrave-Graham (1997) Modular Small-Root Lifting & Coppersmith (1996) N^(1/d) Barrier.
Verifies:
1. Exact Fraction LLL (delta = 3/4) on Coppersmith shift lattices for degree d = 2
   (4 instances, w = 8, m = 3, t = 2) and degree d = 3 (4 instances, w = 8, m = 2, t = 2).
2. Exact lower-triangular determinant identity det(L) = N^(d*m*(m+1)/2) * X^(w*(w-1)/2).
3. Howgrave-Graham L1 and L2 lifting conditions and exact integer root recovery h(x_0) == 0 in Z.
4. Sharp N^(1/d) barrier across 440 parameter triples (d in {2..5}, m in {1..10}, t in {0..10})
   confirming N^E_N * X^E_X > N^(m*w) whenever X^d >= N, plus exact t = 0 asymptotic sharpness.
"""
import json
import math
import random
import time
from fractions import Fraction


def poly_mul_int(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                out[i + j] += ai * bj
    return out


def poly_pow_int(a, e):
    res = [1]
    base = list(a)
    while e > 0:
        if e & 1:
            res = poly_mul_int(res, base)
        base = poly_mul_int(base, base)
        e >>= 1
    return res


def poly_eval_int(coeffs, x: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def build_coppersmith_lattice(f_coeffs, N: int, X: int, m: int, t: int):
    """
    Build the exact w x w (w = d*m + t) lower-triangular Coppersmith shift matrix
    for monic polynomial f of degree d = len(f_coeffs) - 1.
    Row k represents the coefficient vector of g_k(X * x).
    """
    d = len(f_coeffs) - 1
    assert f_coeffs[-1] == 1, "f must be monic"
    w = d * m + t
    f_pows = [poly_pow_int(f_coeffs, i) for i in range(m + 1)]
    rows = []
    # N-shifts: 0 <= i < m, 0 <= j < d
    for i in range(m):
        N_pow = N ** (m - i)
        fi = f_pows[i]
        for j in range(d):
            row = [0] * w
            for c_idx, c_val in enumerate(fi):
                deg = c_idx + j
                row[deg] = N_pow * c_val * (X ** deg)
            rows.append(row)
    # x-shifts: 0 <= j < t
    fm = f_pows[m]
    for j in range(t):
        row = [0] * w
        for c_idx, c_val in enumerate(fm):
            deg = c_idx + j
            row[deg] = c_val * (X ** deg)
        rows.append(row)
    assert len(rows) == w
    # Verify exact lower-triangularity and diagonal entries
    for r_idx in range(w):
        for c_idx in range(r_idx + 1, w):
            assert rows[r_idx][c_idx] == 0
        expected_diag = (N ** (m - r_idx // d) if r_idx < d * m else 1) * (X ** r_idx)
        assert rows[r_idx][r_idx] == expected_diag
    return rows


def dot_frac(u, v) -> Fraction:
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


def gram_schmidt_exact(B):
    """Exact Fraction Gram-Schmidt orthogonalization of integer basis B."""
    n = len(B)
    m = len(B[0])
    B_star = []
    mu = [[Fraction(0)] * n for _ in range(n)]
    B_norm = []
    for i in range(n):
        v = [Fraction(x) for x in B[i]]
        for j in range(i):
            mu_ij = dot_frac(B[i], B_star[j]) / B_norm[j]
            mu[i][j] = mu_ij
            v = [v[k] - mu_ij * B_star[j][k] for k in range(m)]
        B_star.append(v)
        B_norm.append(dot_frac(v, v))
    return B_star, mu, B_norm


def lll_exact(B_in, delta=Fraction(3, 4)):
    """Exact rational LLL reduction (Lenstra-Lenstra-Lovasz 1982) over integers."""
    B = [list(row) for row in B_in]
    n = len(B)
    m = len(B[0])
    B_star, mu, B_norm = gram_schmidt_exact(B)
    k = 1
    while k < n:
        # Size-reduce row k against j = k-1 .. 0
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = round(mu[k][j])
                if q != 0:
                    for col in range(m):
                        B[k][col] -= q * B[j][col]
                    for r_idx in range(j):
                        mu[k][r_idx] -= q * mu[j][r_idx]
                    mu[k][j] -= q
        # Lovasz condition
        if B_norm[k] >= (delta - mu[k][k - 1] ** 2) * B_norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            B_star, mu, B_norm = gram_schmidt_exact(B)
            k = max(k - 1, 1)
    # Certify exact LLL invariants
    B_star, mu, B_norm = gram_schmidt_exact(B)
    for i in range(n):
        for j in range(i):
            assert abs(mu[i][j]) <= Fraction(1, 2)
    for i in range(1, n):
        assert B_norm[i] >= (delta - mu[i][i - 1] ** 2) * B_norm[i - 1]
    det_sq = Fraction(1)
    for norm in B_norm:
        det_sq *= norm
    return B, det_sq


def main():
    t0 = time.perf_counter()
    rng = random.Random(20261221)

    # Certified 30-bit primes for synthetic 60-bit RSA-like moduli N = p * q
    primes30 = [1073741789, 1073741827, 1073741831, 1073741833, 1073741839, 1073741843]

    # ------------------------------------------------------------------
    # 1. Degree d = 2 Coppersmith shift lattices (m = 3, t = 2, w = 8)
    # ------------------------------------------------------------------
    d2_verified = 0
    for idx in range(4):
        N = primes30[idx] * primes30[idx + 1]
        m, t = 3, 2
        d = 2
        w = d * m + t  # 8
        X = int(N ** 0.34)
        x0 = (1 if idx % 2 == 0 else -1) * rng.randrange(X // 4, X)
        r1 = rng.randrange(1, N)
        # Monic f(x) = (x - x0)*(x - r1) mod N
        c0 = (x0 * r1) % N
        c1 = (-(x0 + r1)) % N
        f = [c0, c1, 1]
        assert poly_eval_int(f, x0) % N == 0

        L = build_coppersmith_lattice(f, N, X, m, t)
        expected_det = (N ** (d * m * (m + 1) // 2)) * (X ** (w * (w - 1) // 2))
        diag_prod = 1
        for k in range(w):
            diag_prod *= L[k][k]
        assert diag_prod == expected_det

        B_red, det_sq = lll_exact(L)
        assert det_sq == Fraction(expected_det * expected_det)

        v0 = B_red[0]
        # Verify Howgrave-Graham L2 and L1 bounds: sqrt(w) * ||v0||_2 < N^m and ||v0||_1 < N^m
        l2_sq = sum(c * c for c in v0)
        l1 = sum(abs(c) for c in v0)
        Nm = N ** m
        assert w * l2_sq < Nm * Nm
        assert l1 < Nm

        # Recover integer polynomial h(x) and certify h(x0) == 0 identically over Z!
        h = []
        for j in range(w):
            assert v0[j] % (X ** j) == 0
            h.append(v0[j] // (X ** j))
        assert any(c != 0 for c in h)
        assert poly_eval_int(h, x0) == 0
        d2_verified += 1

    # ------------------------------------------------------------------
    # 2. Degree d = 3 Coppersmith shift lattices (m = 2, t = 2, w = 8)
    # ------------------------------------------------------------------
    d3_verified = 0
    for idx in range(4):
        N = primes30[idx] * primes30[idx + 2]
        m, t = 2, 2
        d = 3
        w = d * m + t  # 8
        X = int(N ** 0.19)
        x0 = (1 if idx % 2 == 0 else -1) * rng.randrange(X // 4, X)
        r1 = rng.randrange(1, N)
        r2 = rng.randrange(1, N)
        # Monic f(x) = (x - x0)*(x - r1)*(x - r2) mod N
        f = [
            (-x0 * r1 * r2) % N,
            (x0 * r1 + x0 * r2 + r1 * r2) % N,
            (-(x0 + r1 + r2)) % N,
            1,
        ]
        assert poly_eval_int(f, x0) % N == 0

        L = build_coppersmith_lattice(f, N, X, m, t)
        expected_det = (N ** (d * m * (m + 1) // 2)) * (X ** (w * (w - 1) // 2))
        diag_prod = 1
        for k in range(w):
            diag_prod *= L[k][k]
        assert diag_prod == expected_det

        B_red, det_sq = lll_exact(L)
        assert det_sq == Fraction(expected_det * expected_det)

        v0 = B_red[0]
        l2_sq = sum(c * c for c in v0)
        l1 = sum(abs(c) for c in v0)
        Nm = N ** m
        assert w * l2_sq < Nm * Nm
        assert l1 < Nm

        h = []
        for j in range(w):
            assert v0[j] % (X ** j) == 0
            h.append(v0[j] // (X ** j))
        assert any(c != 0 for c in h)
        assert poly_eval_int(h, x0) == 0
        d3_verified += 1

    # ------------------------------------------------------------------
    # 3. Sharp N^(1/d) barrier across 440 parameter triples & asymptotic check
    # ------------------------------------------------------------------
    N_test = primes30[0] * primes30[1]
    barrier_triples = 0
    for d in (2, 3, 4, 5):
        # X_ceil = smallest integer with X_ceil^d >= N_test
        X_ceil = int(N_test ** (1.0 / d))
        while X_ceil ** d < N_test:
            X_ceil += 1
        assert X_ceil ** d >= N_test
        for m in range(1, 11):
            for t in range(0, 11):
                w = d * m + t
                E_N = d * m * (m + 1) // 2
                E_X = w * (w - 1) // 2
                gap = 2 * E_X - 2 * d * (m * w - E_N)
                assert gap == t * (t - 1) + d * (d - 1) * m
                assert gap > 0
                # Check strict inequality N^(m*w) < N^E_N * X_ceil^E_X using log-free integer powers
                # (check exact exponent inequality d*(m*w - E_N) < E_X, plus exact big-int check for m <= 4)
                assert d * (m * w - E_N) < E_X
                if m <= 4 and t <= 4:
                    assert (N_test ** (m * w)) < (N_test ** E_N) * (X_ceil ** E_X)
                barrier_triples += 1

        # Verify exact t = 0 asymptotic sharpness identity in Fraction
        for m in (2, 5, 10, 50):
            w0 = d * m
            E_N0 = d * m * (m + 1) // 2
            E_X0 = w0 * (w0 - 1) // 2
            ratio = Fraction(m * w0 - E_N0, E_X0)
            assert ratio == Fraction(m - 1, d * m - 1)
            assert Fraction(1, d) - ratio == Fraction(d - 1, d * (d * m - 1))

    elapsed = round(time.perf_counter() - t0, 4)
    result = {
        "all_checks_passed": True,
        "degree2_instances_lifted": d2_verified,
        "degree3_instances_lifted": d3_verified,
        "lll_determinants_exact": True,
        "howgrave_graham_l1_l2_all_passed": True,
        "barrier_triples_verified": barrier_triples,
        "t0_asymptotic_sharpness_ok": True,
        "no_sub_sqrt_claim": True,
        "no_wall_clock_claim": True,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
T-10574: Kernel-lattice LLL short-vector pseudorandomness of doubling-orbit x-coordinates
on prime-order E(F_p).

Pure-stdlib deterministic verifier.
  - Certifies 4 curves (a=1, minimal b>=1 with prime group order r != p)
  - Finds lexicographically smallest affine point P on each curve
  - For each (p,d) cell with d in {3,4,5}: 100 doubling-orbit kernel lattices +
    100 seeded random control kernel lattices (12 cells, 2400 lattices total)
  - Exact delta=3/4 Fraction-GS LLL reduction
  - Exact integer congruence and LLL determinant-bound checks
  - Welch z per cell + Stouffer Z_pool; judges all 3 hypothesis clauses
  - Runtime target: < 90 seconds
"""

import math
import random
import json
import time
from fractions import Fraction
from math import gcd, isqrt, log, sqrt


# ---------------- Modular arithmetic ----------------

def is_prime(n):
    """Deterministic Miller-Rabin, more than sufficient for n ~ 2.5e4."""
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def mod_inv(a, p):
    return pow(a % p, p - 2, p)


# ---------------- Elliptic curve (y^2 = x^3 + ax + b over F_p) ----------------

def ec_order(a, b, p):
    """Naive point counting: #E(F_p) = 1 + sum_x (1 + legendre(rhs))."""
    count = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        ls = legendre(rhs, p)
        if ls == 1:
            count += 2
        elif ls == 0:
            count += 1
    return count


def ec_find_curve(p):
    """Minimal b >= 1 with 4+27b^2 != 0 mod p and prime r = #E(F_p) != p."""
    a = 1
    b = 1
    while True:
        if (4 * a * a * a + 27 * b * b) % p != 0:
            r = ec_order(a, b, p)
            if is_prime(r) and r != p:
                return a, b, r
        b += 1


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1 + a) * mod_inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * mod_inv((x2 - x1) % p, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_find_smallest_point(a, b, p):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) >= 0:
            for y in range(p):
                if y * y % p == rhs:
                    return (x, y)
    return None


# ---------------- Exact LLL (Fraction Gram-Schmidt, delta=3/4) ----------------

def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def gram_schmidt(B):
    n = len(B)
    B_star = []
    mu = [[Fraction(0)] * n for _ in range(n)]
    norm_sq = [Fraction(0)] * n
    for i in range(n):
        b_i = [Fraction(x) for x in B[i]]
        for j in range(i):
            if norm_sq[j] == 0:
                mu[i][j] = Fraction(0)
            else:
                mu[i][j] = dot([Fraction(x) for x in B[i]], B_star[j]) / norm_sq[j]
            b_i = [b_i[k] - mu[i][j] * B_star[j][k] for k in range(len(b_i))]
        B_star.append(b_i)
        norm_sq[i] = dot(b_i, b_i)
    return B_star, mu, norm_sq


def nearest_int(f):
    """Round Fraction to nearest integer (half up)."""
    fl = math.floor(f)
    if f - fl >= Fraction(1, 2):
        return fl + 1
    return fl


def lll_reduce(B, delta=Fraction(3, 4)):
    """Exact LLL reduction with delta=3/4. Returns list of integer row vectors."""
    B = [list(v) for v in B]
    n = len(B)
    if n <= 1:
        return B

    B_star, mu, norm_sq = gram_schmidt(B)

    k = 1
    while k < n:
        # Size-reduce B[k] by B[k-1], B[k-2], ..., B[0]
        for j in range(k - 1, -1, -1):
            if norm_sq[j] == 0:
                continue
            r = nearest_int(mu[k][j])
            if r != 0:
                for i in range(len(B[k])):
                    B[k][i] -= r * B[j][i]
                B_star, mu, norm_sq = gram_schmidt(B)

        # Lovasz condition
        if norm_sq[k] >= (delta - mu[k][k - 1] ** 2) * norm_sq[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            B_star, mu, norm_sq = gram_schmidt(B)
            k = max(k - 1, 1)

    return B


# ---------------- Kernel lattice ----------------

def kernel_lattice_basis(v, p):
    """Basis of L(v;p) = {c in Z^d : sum c_i v_i ≡ 0 (mod p)}.
    Standard construction: find k with v_k != 0; use p*e_k and
    e_j - (v_j * v_k^{-1}) * e_k for j != k.  Determinant = p."""
    d = len(v)
    k = None
    for i in range(d):
        if v[i] % p != 0:
            k = i
            break
    if k is None:
        return [[1 if i == j else 0 for j in range(d)] for i in range(d)]

    vk_inv = mod_inv(v[k], p)
    basis = []
    for j in range(d):
        row = [0] * d
        if j == k:
            row[k] = p
        else:
            row[j] = 1
            row[k] = (-v[j] * vk_inv) % p
        basis.append(row)
    return basis


def vector_in_lattice(b1, v, p):
    return sum(b1[i] * v[i] for i in range(len(b1))) % p == 0


# ---------------- Main experiment ----------------

def run_cell(p, a, b, r, P, d, M=100, seed=None):
    """Run one (p,d) cell. Returns stats dict."""
    max_k = M * (1 << (d - 1))  # max multiplier needed: m * 2^(d-1)

    # Compute x(k*P) incrementally for k = 1..max_k
    x_coords = [None] * (max_k + 1)
    Q = None
    for k in range(1, max_k + 1):
        Q = ec_add(Q, P, a, p)
        x_coords[k] = Q[0]

    y_ec = []
    violations = 0
    bound_violations = 0

    log_p_over_d = math.log(p) / d
    log_bound_factor = (d - 1) * math.log(2) / 4  # ln(2^((d-1)/4))
    bound_log_sq = 2 * (log_bound_factor + log_p_over_d)  # ln(bound)^2

    for m in range(1, M + 1):
        v = [x_coords[m * (1 << j)] % p for j in range(d)]

        basis = kernel_lattice_basis(v, p)
        reduced = lll_reduce(basis)
        b1 = reduced[0]

        # Congruence check: b1 must be in the kernel lattice
        if not vector_in_lattice(b1, v, p):
            violations += 1

        # LLL determinant-bound check: ||b1||_2 <= 2^((d-1)/4) * p^(1/d)
        # Compare squared norms to avoid sqrt: ||b1||^2 <= 2^((d-1)/2) * p^(2/d)
        norm_sq_b1 = dot(b1, b1)
        if norm_sq_b1 > math.exp(bound_log_sq):
            bound_violations += 1

        # Normalized log-norm: y(v) = ln(||b1||_2 / p^(1/d))
        y = 0.5 * math.log(norm_sq_b1) - log_p_over_d
        y_ec.append(y)

    # Control vectors: matched uniform random nonzero vectors in F_p^d
    rng = random.Random(seed)
    y_rand = []
    for _ in range(M):
        while True:
            v = [rng.randrange(p) for _ in range(d)]
            if any(vi != 0 for vi in v):
                break
        basis = kernel_lattice_basis(v, p)
        reduced = lll_reduce(basis)
        b1 = reduced[0]
        norm_sq_b1 = dot(b1, b1)
        y = 0.5 * math.log(norm_sq_b1) - log_p_over_d
        y_rand.append(y)

    # Welch two-sample statistic
    mean_ec = sum(y_ec) / M
    mean_rand = sum(y_rand) / M
    var_ec = sum((y - mean_ec) ** 2 for y in y_ec) / (M - 1)
    var_rand = sum((y - mean_rand) ** 2 for y in y_rand) / (M - 1)

    denom = math.sqrt(var_ec / M + var_rand / M)
    z = (mean_ec - mean_rand) / denom if denom > 0 else 0.0

    return {
        'p': p, 'd': d,
        'mean_ec': mean_ec, 'mean_rand': mean_rand,
        'var_ec': var_ec, 'var_rand': var_rand,
        'z': z,
        'violations': violations,
        'bound_violations': bound_violations,
    }


def main():
    t0 = time.time()
    primes = [10007, 15013, 20011, 25013]
    dims = [3, 4, 5]
    M = 100

    print("=== Step 1: Curve certification ===")
    curves = {}
    for p in primes:
        a, b, r = ec_find_curve(p)
        curves[p] = (a, b, r)
        disc = (4 * a * a * a + 27 * b * b) % p
        assert disc != 0, f"Discriminant zero for p={p}, b={b}"
        assert is_prime(r), f"Order not prime for p={p}, r={r}"
        assert r != p, f"Order equals p for p={p}"
        print(f"  p={p}: a={a}, b={b}, r={r} (prime), r!=p, disc={disc} != 0")

    print("\n=== Step 2: Find generator P and verify [r]P = O ===")
    curve_data = {}
    for p in primes:
        a, b, r = curves[p]
        P = ec_find_smallest_point(a, b, p)
        assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0, "P not on curve"
        rP = ec_mul(r, P, a, p)
        assert rP is None, f"[r]P != O for p={p}"
        print(f"  p={p}: P={P}, [r]P=O verified")
        curve_data[p] = (a, b, r, P)

    print("\n=== Step 3: Run 12 cells (4 primes x 3 dims), 200 lattices/cell ===")
    results = []
    all_z = []
    total_violations = 0
    total_bound_violations = 0
    max_abs_z = 0.0

    for p in primes:
        a, b, r, P = curve_data[p]
        for d in dims:
            seed = 20261231 + 100 * p + d
            res = run_cell(p, a, b, r, P, d, M=M, seed=seed)
            results.append(res)
            all_z.append(res['z'])
            total_violations += res['violations']
            total_bound_violations += res['bound_violations']
            max_abs_z = max(max_abs_z, abs(res['z']))
            elapsed = time.time() - t0
            print(f"  p={p}, d={d}: z={res['z']:+.4f}, "
                  f"violations={res['violations']}, bound_violations={res['bound_violations']}, "
                  f"mean_ec={res['mean_ec']:+.4f}, mean_rand={res['mean_rand']:+.4f} "
                  f"[t={elapsed:.1f}s]")

    # Stouffer pooled score
    Z_pool = sum(all_z) / math.sqrt(len(all_z))

    elapsed = time.time() - t0

    # Judge hypothesis clauses
    clause1 = (total_violations == 0 and total_bound_violations == 0)
    clause2 = (max_abs_z <= 3.2)
    clause3 = (abs(Z_pool) <= 2.5)
    hypothesis_holds = clause1 and clause2 and clause3

    print(f"\n=== Results (elapsed={elapsed:.1f}s) ===")
    print(f"  Total congruence violations:    {total_violations}")
    print(f"  Total LLL bound violations:     {total_bound_violations}")
    print(f"  Max |z_{p,d}|:                   {max_abs_z:.4f}")
    print(f"  Stouffer Z_pool:                {Z_pool:+.4f}")
    print(f"  Clause 1 (0 violations):        {clause1}")
    print(f"  Clause 2 (max|z| <= 3.2):       {clause2}")
    print(f"  Clause 3 (|Z_pool| <= 2.5):     {clause3}")
    print(f"  Hypothesis holds:               {hypothesis_holds}")

    output = {
        "ok": True,
        "elapsed_seconds": elapsed,
        "total_violations": total_violations,
        "total_bound_violations": total_bound_violations,
        "max_abs_z": max_abs_z,
        "Z_pool": Z_pool,
        "clause1": clause1,
        "clause2": clause2,
        "clause3": clause3,
        "hypothesis_holds": hypothesis_holds,
        "cells": [
            {
                "p": r['p'], "d": r['d'],
                "mean_ec": r['mean_ec'], "mean_rand": r['mean_rand'],
                "z": r['z'],
                "violations": r['violations'],
                "bound_violations": r['bound_violations'],
            }
            for r in results
        ]
    }
    print(json.dumps(output, separators=(',', ':')))
    return 0


if __name__ == "__main__":
    exit(main())
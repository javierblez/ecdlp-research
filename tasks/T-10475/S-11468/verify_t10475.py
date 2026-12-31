#!/usr/bin/env python3
"""T-10475 verifier: simultaneous Diophantine approximation LLL pseudorandomness
of consecutive x-coordinates on prime-order E(F_p). Pure stdlib, deterministic.

Checks every clause of the hypothesis:
  (1) zero LLL postcondition violations (congruence / determinant / size-reduction / Lovasz)
  (2) |Welch z_{p,d}| <= 3.5 in all 12 cells
  (3) |pooled Stouffer Z| <= 2.5
  (4) min gamma(curve) >= 0.75 * min gamma(control) in all 12 cells

Prints a compact JSON object on the final stdout line prefixed with ECDLP_RESULT_JSON.
"""

import random
import statistics
import math
import json
import time
from fractions import Fraction

PRIMES = [5003, 10007, 20011, 40009]
DIMS = [4, 6, 8]
M = 60
DELTA = Fraction(3, 4)
SEED_CURVE_BASE = 20261231
SEED_CTRL_BASE = 20269999

# --------------------------- elliptic curve ---------------------------

def legendre(a, p):
    return pow(a % p, (p - 1) // 2, p)


def mod_sqrt(a, p):
    """Smallest modular square root of a mod p (Tonelli-Shanks), or None."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    Q = p - 1
    S = 0
    while Q % 2 == 0:
        Q //= 2
        S += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    c = pow(z, Q, p)
    t = pow(a, Q, p)
    R = pow(a, (Q + 1) // 2, p)
    M_s = S
    while True:
        if t == 1:
            return R
        i = 1
        tmp = t * t % p
        while tmp != 1:
            tmp = tmp * tmp % p
            i += 1
        b = c
        for _ in range(M_s - i - 1):
            b = b * b % p
        M_s = i
        c = b * b % p
        t = t * c % p
        R = R * b % p


def ec_add(P, Q, p, a=1):
    if P is None:
        return Q
    if Q is None:
        return None
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        m = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p, a=1):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        n >>= 1
    return R


def count_points(a, b, p):
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif legendre(rhs, p) == 1:
            cnt += 2
    return cnt


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def find_curve_and_point(p):
    a = 1
    b = 1
    while True:
        if (4 * a * a * a + 27 * b * b) % p == 0:
            b += 1
            continue
        r = count_points(a, b, p)
        if r != p and is_prime(r):
            break
        b += 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            return a, b, r, (x, 0)
        if legendre(rhs, p) == 1:
            y = mod_sqrt(rhs, p)
            y = min(y, p - y)
            return a, b, r, (x, y)
    raise AssertionError("no point found")


# --------------------------- exact LLL (delta=3/4) ---------------------------

def gram_schmidt(B):
    n = len(B)
    m = len(B[0])
    Bs = [[Fraction(0)] * m for _ in range(n)]
    mu = [[Fraction(0)] * n for _ in range(n)]
    norm = [Fraction(0)] * n
    for i in range(n):
        Bs[i] = [Fraction(x) for x in B[i]]
        for j in range(i):
            if norm[j] == 0:
                mu[i][j] = Fraction(0)
            else:
                mu[i][j] = sum(Fraction(B[i][k]) * Bs[j][k] for k in range(m)) / norm[j]
                for k in range(m):
                    Bs[i][k] -= mu[i][j] * Bs[j][k]
        norm[i] = sum(x * x for x in Bs[i])
    return mu, norm


def lll_reduce(B, delta=DELTA):
    """Exact LLL with incremental size reduction and Fraction Gram-Schmidt."""
    B = [[int(x) for x in row] for row in B]
    n = len(B)
    m = len(B[0])
    mu, norm = gram_schmidt(B)
    k = 1
    while k < n:
        # size-reduce B[k] by B[k-1] ... B[0]
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > Fraction(1, 2):
                q = (mu[k][j] + Fraction(1, 2)) // 1  # nearest integer (floor)
                if q != 0:
                    B[k] = [B[k][i] - q * B[j][i] for i in range(m)]
                    mu[k][j] -= q
                    for h in range(j):
                        mu[k][h] -= q * mu[j][h]
        # Lovasz condition
        if norm[k] >= (delta - mu[k][k - 1] ** 2) * norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, norm = gram_schmidt(B)
            k = max(k - 1, 1)
    return B, mu, norm


def verify_postconditions(Bred, mu, norm, xs, p, d):
    """Return list of violation descriptions (empty = all clean)."""
    n = len(Bred)
    m = len(Bred[0])
    viol = []
    # determinant: prod ||b_i*||^2 == det^2 == p^{2d}
    prod = Fraction(1)
    for i in range(n):
        prod *= norm[i]
    if prod != Fraction(p ** (2 * d)):
        viol.append(f"determinant prod||bi*||^2={prod} != p^{{2d}}={p ** (2 * d)}")
    # congruence: row u: u_i == u_0 * x_i (mod p)
    for i, row in enumerate(Bred):
        u0 = row[0]
        for j in range(1, d + 1):
            if (row[j] - u0 * xs[j - 1]) % p != 0:
                viol.append(f"congruence row {i} coord {j}")
                break
    # size reduction & Lovasz
    for i in range(1, n):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                viol.append(f"size-reduction mu[{i}][{j}]={mu[i][j]}")
                break
        if norm[i] < (DELTA - mu[i][i - 1] ** 2) * norm[i - 1]:
            viol.append(f"Lovasz row {i}")
    return viol


def shortest_row_norm(Bred):
    best = None
    for row in Bred:
        n2 = sum(x * x for x in row)
        if n2 == 0:
            continue
        if best is None or n2 < best:
            best = n2
    return best


def welch_z(a, b):
    na = len(a)
    nb = len(b)
    ma = statistics.mean(a)
    mb = statistics.mean(b)
    va = statistics.variance(a) if na > 1 else 0.0
    vb = statistics.variance(b) if nb > 1 else 0.0
    denom = math.sqrt(va / na + vb / nb)
    if denom == 0:
        return 0.0
    return (ma - mb) / denom


def main():
    t0 = time.time()
    curve_certs = []
    cell_results = []
    total_violations = 0
    total_lattices = 0

    for p in PRIMES:
        a, b, r, P = find_curve_and_point(p)
        curve_certs.append({"p": p, "a": a, "b": b, "r": r, "P": list(P)})
        # sanity: [r]P = O
        assert ec_mul(r, P, p, a) is None
        for d in DIMS:
            seed_c = SEED_CURVE_BASE + 100 * p + d
            seed_x = SEED_CTRL_BASE + 100 * p + d
            rng_c = random.Random(seed_c)
            rng_x = random.Random(seed_x)
            ks = rng_c.sample(range(1, r - d), M)
            ctrl = [[rng_x.randint(0, p - 1) for _ in range(d)] for _ in range(M)]

            def gammas(vectors):
                out = []
                for vec in vectors:
                    # vec: list of x-coordinates (curve) or random ints (control)
                    xs = list(vec)
                    B = [[1] + xs]
                    for j in range(d):
                        row = [0] * (d + 1)
                        row[j + 1] = p
                        B.append(row)
                    Bred, mu, norm = lll_reduce(B, DELTA)
                    n2 = shortest_row_norm(Bred)
                    gamma = math.sqrt(n2) / (p ** (d / (d + 1)))
                    out.append((gamma, Bred, mu, norm, xs))
                return out

            # For curve vectors we need to compute x-coords of [k]P..[k+d-1]P
            curve_vecs = []
            for k in ks:
                R = ec_mul(k, P, p, a)
                xs = []
                for j in range(d):
                    xs.append(R[0])
                    R = ec_add(R, P, p, a)
                curve_vecs.append(xs)

            cres = gammas(curve_vecs)
            xres = gammas(ctrl)

            cg = [t[0] for t in cres]
            xg = [t[0] for t in xres]

            # postcondition verification on all lattices (recompute GS cleanly)
            violations = 0
            for gamma, Bred, mu, norm, xs in cres + xres:
                mu2, norm2 = gram_schmidt([[int(x) for x in row] for row in Bred])
                viol = verify_postconditions(Bred, mu2, norm2, xs, p, d)
                violations += len(viol)
                if viol and total_lattices < 3:
                    print("VIOLATIONS:", viol, flush=True)
            total_violations += violations
            total_lattices += len(cres) + len(xres)

            z = welch_z(cg, xg)
            cell = {
                "p": p, "d": d,
                "curve_mean": statistics.mean(cg),
                "curve_std": statistics.pstdev(cg),
                "curve_min": min(cg),
                "ctrl_mean": statistics.mean(xg),
                "ctrl_std": statistics.pstdev(xg),
                "ctrl_min": min(xg),
                "welch_z": z,
                "min_ratio": min(cg) / min(xg) if min(xg) > 0 else float("nan"),
            }
            cell_results.append(cell)
            print(f"p={p} d={d} z={z:+.4f} curve_min={min(cg):.6f} "
                  f"ctrl_min={min(xg):.6f} ratio={cell['min_ratio']:.4f} "
                  f"viol={violations}", flush=True)

    Z_pool = sum(c["welch_z"] for c in cell_results) / math.sqrt(len(cell_results))

    # Evaluate hypothesis clauses
    clause1 = total_violations == 0
    clause2 = all(abs(c["welch_z"]) <= 3.5 for c in cell_results)
    clause3 = abs(Z_pool) <= 2.5
    clause4 = all(c["min_ratio"] >= 0.75 for c in cell_results)
    all_clauses = clause1 and clause2 and clause3 and clause4

    result = {
        "ok": True,
        "curve_certs": curve_certs,
        "cells": cell_results,
        "total_violations": total_violations,
        "total_lattices": total_lattices,
        "Z_pool": Z_pool,
        "clause1_zero_violations": clause1,
        "clause2_max_welch": clause2,
        "clause3_stouffer": clause3,
        "clause4_min_ratio": clause4,
        "hypothesis_supported": all_clauses,
        "outcome": "supports" if all_clauses else "refutes",
        "elapsed_s": round(time.time() - t0, 2),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

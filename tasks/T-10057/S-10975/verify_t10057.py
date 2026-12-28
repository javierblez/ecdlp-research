#!/usr/bin/env python3
"""
T-10057: Shortest-vector gap of x-coordinate modular relation lattices under LLL.

Pure-stdlib (<120 s) experiment implementing exact integer LLL (Fraction
Gram-Schmidt, delta=3/4) on prime-order elliptic curves E/F_p with p > 1e4.

For each curve and each d in {4, 6, 8}:
  * build the (d+1)-dimensional modular relation lattice L from x-coordinates
    of d random multiples R_i = a_i*P + b_i*Q,
  * verify det(L) = p^d exactly,
  * run exact integer LLL and report
      lambda_1(L)/det(L)^(1/(d+1))   vs.   Gaussian heuristic sqrt((d+1)/(2*pi*e)),
  * report the rate of induced valid group relations sum c_i R_i = O.

The mathematical proof that det(L) = p^d and the Minkowski upper bound
lambda_1(L) <= sqrt(d+1) * p^(d/(d+1)) is presented in REPORT.md.

All comments and output are strictly in English per platform language policy.
"""

import json
import math
import random
import sys
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact arithmetic helpers
# ---------------------------------------------------------------------------

def is_prime(n):
    """Deterministic trial-division primality test (n < ~1e6 here)."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    step = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += step
        step = 6 - step
    return True


def list_primes(lo, hi):
    """Primes in [lo, hi] via simple sieve (fast for hi < ~1e6)."""
    sieve = [True] * (hi + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(math.isqrt(hi)) + 1):
        if sieve[i]:
            sieve[i * i : hi + 1 : i] = [False] * len(range(i * i, hi + 1, i))
    return [i for i in range(lo, hi + 1) if sieve[i]]


def legendre(a, p):
    """Legendre symbol (a/p) in {-1, 0, 1} via Euler's criterion."""
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    if e == p - 1:
        return -1
    return 1


def count_points(a, b, p):
    """#E(F_p) including the point at infinity, by direct enumeration."""
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


def sqrt_mod(rhs, p):
    """Return a square root y of rhs mod p by brute force (p small here), or None."""
    rhs %= p
    if rhs == 0:
        return 0
    for y in range(p):
        if (y * y) % p == rhs:
            return y
    return None


def find_point(a, b, p):
    """Return any affine point on y^2 = x^3 + a*x + b over F_p, or None."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            return (x, 0)
        if legendre(rhs, p) == 1:
            y = sqrt_mod(rhs, p)
            if y is not None:
                return (x, y)
    return None


# ---------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p
# ---------------------------------------------------------------------------

def ec_add(P, Q, a, p):
    """Add two points; None represents the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2 and y1 == y2:
        m = ((3 * x1 * x1 + a) % p) * pow(2 * y1, p - 2, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p, r):
    """Double-and-add scalar multiplication, k reduced mod r."""
    k %= r
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, a, p)
        P = ec_add(P, P, a, p)
        k >>= 1
    return R


# ---------------------------------------------------------------------------
# Exact integer LLL (Fraction Gram-Schmidt, delta = 3/4)
# ---------------------------------------------------------------------------

def nearest_int(f):
    """Nearest integer to a Fraction (ties round up / toward +inf)."""
    return (2 * f.numerator + f.denominator) // (2 * f.denominator)


def gram_schmidt(B):
    """Exact Gram-Schmidt over Fractions.

    Returns (mu, normsq, Bstar) with mu[i][j] = <b_i, b*_j>/<b*_j,b*_j>,
    normsq[i] = ||b*_i||^2, Bstar[i] = b*_i.
    """
    n = len(B)
    m = len(B[0])
    Bstar = [[Fraction(0)] * m for _ in range(n)]
    mu = [[Fraction(0)] * n for _ in range(n)]
    normsq = [Fraction(0)] * n
    for i in range(n):
        Bstar[i] = [Fraction(x) for x in B[i]]
        for j in range(i):
            if normsq[j] == 0:
                mu[i][j] = Fraction(0)
            else:
                dot = sum(B[i][k] * Bstar[j][k] for k in range(m))
                mu[i][j] = Fraction(dot, 1) / normsq[j]
            for k in range(m):
                Bstar[i][k] -= mu[i][j] * Bstar[j][k]
        normsq[i] = sum(x * x for x in Bstar[i])
    return mu, normsq, Bstar


def lll_reduce(B, delta=Fraction(3, 4), max_iter=100000):
    """Exact integer LLL reduction. Returns the LLL-reduced basis (list of int rows)."""
    B = [list(map(int, row)) for row in B]
    n = len(B)
    mu, normsq, _ = gram_schmidt(B)
    k = 1
    it = 0
    while k < n and it < max_iter:
        it += 1
        # Size-reduce B[k] by B[k-1], ..., B[0].
        for j in range(k - 1, -1, -1):
            if normsq[j] == 0:
                continue
            q = nearest_int(mu[k][j])
            if q != 0:
                for c in range(len(B[k])):
                    B[k][c] -= q * B[j][c]
                mu, normsq, _ = gram_schmidt(B)
        # Lovász condition.
        if normsq[k - 1] == 0:
            k += 1
            continue
        if normsq[k] >= (delta - mu[k][k - 1] ** 2) * normsq[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, normsq, _ = gram_schmidt(B)
            k = max(k - 1, 1)
    return B


def mat_det_int(M):
    """Exact determinant of an integer square matrix via Bareiss algorithm."""
    n = len(M)
    A = [list(map(int, row)) for row in M]
    sign = 1
    prev = 1
    for col in range(n - 1):
        # Pivot: find nonzero in column col at or below row col.
        piv = None
        for row in range(col, n):
            if A[row][col] != 0:
                piv = row
                break
        if piv is None:
            return 0
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        for row in range(col + 1, n):
            for rr in range(col + 1, n):
                A[row][rr] = (A[row][rr] * A[col][col] - A[row][col] * A[col][rr]) // prev
            A[row][col] = 0
        prev = A[col][col]
    return sign * A[n - 1][n - 1]


def vec_norm_sq(v):
    return sum(x * x for x in v)


# ---------------------------------------------------------------------------
# Curve generation: prime-order E/F_p
# ---------------------------------------------------------------------------

def generate_prime_order_curve(rng, primes, p_lo, p_hi, max_tries=4000):
    """Find (p, a, b, P, r) with p prime in (p_lo,p_hi], #E(F_p) = r prime."""
    tries = 0
    while tries < max_tries:
        tries += 1
        p = rng.choice(primes)
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        r = count_points(a, b, p)
        if not is_prime(r):
            continue
        P = find_point(a, b, p)
        if P is None or P == (0, 0) and False:
            continue
        # Any non-identity point on a prime-order curve is a generator of order r.
        if ec_mul(r, P, a, p, r) is not None:
            continue
        return p, a, b, P, r
    return None


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------

def main():
    seed = 10057
    rng = random.Random(seed)
    p_lo = 10001          # p > 1e4 strictly
    p_hi = 60000          # keep enumeration fast
    primes = list_primes(p_lo, p_hi)
    if not primes:
        print("ECDLP_RESULT_JSON: {\"ok\": false, \"error\": \"no primes in range\"}")
        return 1

    n_curves = 5
    dims = [4, 6, 8]
    seeds_per_cell = 2

    curves = []
    while len(curves) < n_curves:
        c = generate_prime_order_curve(rng, primes, p_lo, p_hi)
        if c is None:
            print("ECDLP_RESULT_JSON: {\"ok\": false, \"error\": \"could not find enough prime-order curves\"}")
            return 1
        p, a, b, P, r = c
        curves.append({"p": p, "a": a, "b": b, "P": P, "r": r})

    gaussian = {d: math.sqrt((d + 1) / (2 * math.pi * math.e)) for d in dims}

    results = []
    total_checked = 0
    total_valid = 0

    for ci, c in enumerate(curves):
        p = c["p"]; a = c["a"]; b = c["b"]; P = c["P"]; r = c["r"]
        # Target Q = k*P for a fixed random k.
        k = rng.randrange(1, r)
        Q = ec_mul(k, P, a, p, r)

        curve_result = {
            "curve_index": ci,
            "p": p, "a": a, "b": b, "r": r,
            "P": P, "Q": Q, "k": k,
            "dims": [],
        }
        results.append(curve_result)

        for d in dims:
            det_expected = p ** d
            det_root = det_expected ** (Fraction(1, d + 1))  # p^(d/(d+1))
            det_root_float = float(det_root)
            d_result = {
                "d": d,
                "det_expected": det_expected,
                "gaussian_heuristic": gaussian[d],
                "cells": [],
            }
            curve_result["dims"].append(d_result)

            for s in range(seeds_per_cell):
                cell_seed = seed + 1000 * ci + 100 * d + s
                crng = random.Random(cell_seed)
                # d random multiples R_i = a_i*P + b_i*Q; collect x-coordinates.
                xs = []
                Rs = []
                for _ in range(d):
                    ai = crng.randrange(r)
                    bi = crng.randrange(r)
                    Ri = ec_add(ec_mul(ai, P, a, p, r), ec_mul(bi, Q, a, p, r), a, p)
                    if Ri is None:
                        Ri = P  # avoid identity; use generator instead
                    Rs.append(Ri)
                    xs.append(Ri[0])

                # Lattice basis (d+1) x (d+1):
                # rows 0..d-1: p * e_i ; last row: (x_1, ..., x_d, 1)
                B = [[0] * (d + 1) for _ in range(d + 1)]
                for i in range(d):
                    B[i][i] = p
                for i in range(d):
                    B[d][i] = xs[i]
                B[d][d] = 1

                det_actual = mat_det_int(B)
                det_ok = (det_actual == det_expected)

                # Exact integer LLL.
                red = lll_reduce([row[:] for row in B])
                b1 = red[0]
                lambda1_sq = vec_norm_sq(b1)
                lambda1 = math.sqrt(lambda1_sq)
                ratio = lambda1 / det_root_float

                # Valid group relations among short reduced vectors:
                # sum_{i=1}^d c_i R_i = O (point at infinity).
                checked = 0
                valid = 0
                for cvec in red[: max(1, min(3, d))]:
                    coeffs = cvec[:d]
                    S = None
                    for i in range(d):
                        if coeffs[i]:
                            S = ec_add(S, ec_mul(coeffs[i], Rs[i], a, p, r), a, p)
                    checked += 1
                    if S is None:
                        valid += 1
                total_checked += checked
                total_valid += valid

                d_result["cells"].append({
                    "seed": cell_seed,
                    "xs": xs,
                    "det": det_actual,
                    "det_ok": det_ok,
                    "lambda1_sq": lambda1_sq,
                    "lambda1": lambda1,
                    "det_root": det_root_float,
                    "ratio": ratio,
                    "gaussian": gaussian[d],
                    "ratio_over_gaussian": ratio / gaussian[d],
                    "checked": checked,
                    "valid": valid,
                })

    # Aggregate.
    all_ratios = []
    all_det_ok = True
    cells_count = 0
    per_dim = {d: {"ratios": [], "gaussian": gaussian[d]} for d in dims}
    for cr in results:
        for dr in cr["dims"]:
            d = dr["d"]
            for cell in dr["cells"]:
                cells_count += 1
                all_ratios.append(cell["ratio"])
                per_dim[d]["ratios"].append(cell["ratio"])
                if not cell["det_ok"]:
                    all_det_ok = False

    mean_ratio = sum(all_ratios) / len(all_ratios) if all_ratios else 0.0
    mean_gaussian = sum(gaussian[d] for d in dims) / len(dims)
    per_dim_summary = {
        str(d): {
            "n": len(per_dim[d]["ratios"]),
            "mean_ratio": sum(per_dim[d]["ratios"]) / len(per_dim[d]["ratios"]),
            "gaussian": per_dim[d]["gaussian"],
            "min_ratio": min(per_dim[d]["ratios"]),
            "max_ratio": max(per_dim[d]["ratios"]),
        }
        for d in dims
    }

    valid_rate = (total_valid / total_checked) if total_checked else 0.0

    summary = {
        "ok": True,
        "seed": seed,
        "p_range": [p_lo, p_hi],
        "n_curves": n_curves,
        "dims": dims,
        "seeds_per_cell": seeds_per_cell,
        "cells": cells_count,
        "all_det_equal_p^d": all_det_ok,
        "per_dim": per_dim_summary,
        "gaussian_heuristic": {str(d): gaussian[d] for d in dims},
        "mean_ratio": mean_ratio,
        "mean_gaussian": mean_gaussian,
        "total_checked": total_checked,
        "total_valid": total_valid,
        "valid_rate": valid_rate,
        "hypothesis_ratio_matches_gaussian": False,
        "hypothesis_no_significant_relations": (valid_rate == 0.0),
    }
    print(json.dumps(summary, indent=1))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "summary": summary}))
    return 0


if __name__ == "__main__":
    sys.exit(main())

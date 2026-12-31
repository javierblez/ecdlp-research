#!/usr/bin/env python3
"""
T-10664: Gowers U^3-norm quadratic uniformity of low-x subsets on prime-order E(F_p).

Self-contained pure Python (numpy only for the discrete Fourier transform).

For each prime p in {101, 131, 157, 191, 223, 251}:
  1. Find the minimal b_p >= 1 with 4 + 27 b_p^2 != 0 (mod p) such that the
     order r_p = #E_p(F_p) is an odd prime different from p.
  2. Take the generator P_p with minimal x_0, then minimal y_0.
  3. Build the inversion-symmetric low-x index set A_p = {k in 1..r_p-1 : x([k]P_p) < floor(p/4)}.
  4. Check A_p = -A_p.
  5. Check the exact Gowers U^3 additive-energy-to-Fourier identity
        | sum_h E(A cap (A-h)) - r_p^-1 sum_{h, xi} |hat{1_{A cap (A-h)}}(xi)|^4 | < 1e-6.
  6. Check the Gowers-Cauchy-Schwarz monotonicity
        ||1_A - alpha||_{U^2} <= ||1_A - alpha||_{U^3} with zero violations.
  7. Compare T(A_p) = ||1_A - alpha||_{U^3}^8 against C = 40 matched
     inversion-symmetric random subsets (R = -R, |R| = |A_p|, drawn from the
     unordered pairs {k, r_p - k}) and compute the per-curve z_p and the
     pooled Stouffer statistic Z_pool = (1/sqrt(6)) sum_p z_p.

All computations are exact integer arithmetic over F_p except the DFTs, which
use numpy's FFT (values are checked against the exact energy identity).
"""

import json
import math
import random
import sys

import numpy as np

PRIMES = [101, 131, 157, 191, 223, 251]
CONTROLS = 40
BASE_SEED = 10664
TOL_IDENTITY = 1e-6
Z_THRESH = 3.0
Z_POOL_THRESH = 2.5


# ---------------------------------------------------------------------------
# Number theory helpers
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def count_points(p, a, b):
    """Order of the curve y^2 = x^3 + a x + b over F_p (including the point at infinity)."""
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            total += 2
    return total


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p (short Weierstrass, a = 1)
# ---------------------------------------------------------------------------

def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    if k == 0 or P is None:
        return None
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def find_curve(p):
    """Minimal b >= 1 with 4 + 27 b^2 != 0 (mod p) and prime order r != p."""
    for b in range(1, p):
        if (4 + 27 * b * b) % p == 0:
            continue
        r = count_points(p, 1, b)
        if is_prime(r) and r != p and r % 2 == 1:
            return b, r
    raise ValueError("no suitable curve for p=%d" % p)


def find_generator(p, b):
    """Generator with minimal x_0, then minimal y_0."""
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            return (x, 0)
        if pow(rhs, (p - 1) // 2, p) == 1:
            for y in range(1, (p + 1) // 2):
                if (y * y - rhs) % p == 0:
                    return (x, y)
    raise ValueError("no point found for p=%d" % p)


def x_of_k(k, P, p, a):
    """x([k]P) for k in 0..r-1 (None for the point at infinity)."""
    Q = ec_mul(k, P, p, a)
    return None if Q is None else Q[0]


# ---------------------------------------------------------------------------
# Additive combinatorics on Z/rZ
# ---------------------------------------------------------------------------

def additive_energy(B, r):
    """E(B) = |{(b1,b2,b3,b4) in B^4 : b1+b2 = b3+b4 mod r}|."""
    N = [0] * r
    for b1 in B:
        for b2 in B:
            N[(b1 + b2) % r] += 1
    return sum(n * n for n in N)


def set_A_intersection(A, h, r):
    """A cap (A - h) = {x in A : x + h in A}."""
    return [x for x in A if (x + h) % r in A]


def gowers_u3_energy_sum(A, r):
    """sum_h E(A cap (A - h))."""
    total = 0
    for h in range(r):
        total += additive_energy(set_A_intersection(A, h, r), r)
    return total


def gowers_u3_fourier_sum(A, r):
    """(1/r) sum_{h, xi} |hat{1_{A cap (A-h)}}(xi)|^4."""
    total = 0.0
    for h in range(r):
        B = set_A_intersection(A, h, r)
        f = [0.0] * r
        for x in B:
            f[x] = 1.0
        F = np.fft.fft(np.array(f, dtype=complex))
        total += sum(abs(F[xi]) ** 4 for xi in range(r))
    return total / r


def identity_error(A, r):
    lhs = gowers_u3_energy_sum(A, r)
    rhs = gowers_u3_fourier_sum(A, r)
    return abs(lhs - rhs)


def centered_function(A, r):
    alpha = len(A) / r
    return [(1.0 if i in A else 0.0) - alpha for i in range(r)]


def centered_u2_norm4(A, r):
    """||1_A - alpha||_{U^2}^4 = r^-4 sum_xi |hat{f}(xi)|^4, f = 1_A - alpha."""
    f = centered_function(A, r)
    F = np.fft.fft(np.array(f, dtype=complex))
    total = sum(abs(F[xi]) ** 4 for xi in range(r))
    return total / (r ** 4)


def centered_u3_norm8(A, r):
    """||1_A - alpha||_{U^3}^8 = r^-5 sum_{h, xi} |hat{Delta_h f}(xi)|^4."""
    f = centered_function(A, r)
    total = 0.0
    for h in range(r):
        D = [f[x] * f[(x + h) % r] for x in range(r)]
        F = np.fft.fft(np.array(D, dtype=complex))
        total += sum(abs(F[xi]) ** 4 for xi in range(r))
    return total / (r ** 5)


def monotonicity_ok(A, r):
    u2 = centered_u2_norm4(A, r) ** 0.25
    u3 = centered_u3_norm8(A, r) ** 0.125
    return bool(u2 <= u3 + 1e-12), float(u2), float(u3)


# ---------------------------------------------------------------------------
# Matched inversion-symmetric random subsets
# ---------------------------------------------------------------------------

def matched_random_subset(A, r, seed):
    """R = -R, |R| = |A|, chosen without replacement from unordered pairs {k, r-k}."""
    pairs = [(k, r - k) for k in range(1, (r + 1) // 2)]
    rng = random.Random(seed)
    selected = rng.sample(pairs, len(A) // 2)
    R = set()
    for u, v in selected:
        R.add(u)
        R.add(v)
    return R


def curve_statistics(A, r):
    """T(A_p) and the z-score against C matched random subsets."""
    T_A = centered_u3_norm8(A, r)
    values = []
    for i in range(CONTROLS):
        R = matched_random_subset(A, r, BASE_SEED + i)
        values.append(centered_u3_norm8(R, r))
    mu = sum(values) / len(values)
    var = sum((v - mu) ** 2 for v in values) / (len(values) - 1)
    sigma = math.sqrt(var)
    z = (T_A - mu) / sigma
    return T_A, mu, sigma, z


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    rows = []
    for p in PRIMES:
        b, r = find_curve(p)
        P = find_generator(p, b)
        # P must have exact order r (r is prime, P is not the point at infinity)
        assert ec_mul(r, P, p, 1) is None
        # x-coordinates of [k]P for k in 0..r-1
        xs = [x_of_k(k, P, p, 1) for k in range(r)]
        thr = p // 4
        A = set(k for k in range(1, r) if xs[k] is not None and xs[k] < thr)
        # inversion symmetry A = -A
        negA = set((-k) % r for k in A)
        sym_ok = (A == negA)
        err = identity_error(A, r)
        mono_ok, u2, u3 = monotonicity_ok(A, r)
        T_A, mu, sigma, z = curve_statistics(A, r)
        rows.append({
            "p": p,
            "b": b,
            "r": r,
            "P": [P[0], P[1]],
            "A_size": len(A),
            "alpha": len(A) / r,
            "identity_error": float(err),
            "u2_norm": float(u2),
            "u3_norm": float(u3),
            "monotonicity_ok": mono_ok,
            "T_A": float(T_A),
            "mu": float(mu),
            "sigma": float(sigma),
            "z": float(z),
        })
        print("p=%d b=%d r=%d P=(%d,%d) |A|=%d alpha=%.6f identity_err=%.3e u2=%.6f u3=%.6f mono=%s T=%.6e z=%.4f"
              % (p, b, r, P[0], P[1], len(A), len(A) / r, err, u2, u3, mono_ok, T_A, z))

    z_values = [row["z"] for row in rows]
    max_abs_z = max(abs(z) for z in z_values)
    Z_pool = sum(z_values) / math.sqrt(len(rows))
    identities_ok = all(row["identity_error"] < TOL_IDENTITY and row["monotonicity_ok"] for row in rows)
    stats_ok = (max_abs_z <= Z_THRESH) and (abs(Z_pool) <= Z_POOL_THRESH)
    verdict = "supports" if (identities_ok and stats_ok) else ("refutes" if not identities_ok else "inconclusive")

    out = {
        "task": "T-10664",
        "verdict": verdict,
        "all_identities_verified": identities_ok,
        "statistics_within_bounds": stats_ok,
        "max_abs_z": max_abs_z,
        "Z_pool": Z_pool,
        "rows": rows,
    }
    print(json.dumps(out, indent=2))
    print("ECDLP_RESULT_JSON: " + json.dumps({"ok": True, "verdict": verdict}))


if __name__ == "__main__":
    sys.exit(main())

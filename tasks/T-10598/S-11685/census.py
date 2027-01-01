#!/usr/bin/env python3
"""
T-10598: Maurer-Wolf smoothness census threshold for small primes.

For each prime r in {47, 17, 5, 101, 257}:
  - Draw 50 deterministic random curves y^2 = x^3 + a*x + b over F_r
    (SHA-256-derived (a,b), redraw on discriminant zero)
  - Compute #E_aux(F_r) by the Legendre-symbol sum
  - Cross-check by brute-force point enumeration over all (x,y) in F_r^2
  - Take the largest prime factor q (trial division + sympy.factorint cross-check)
  - Count seeds with q*q < r

Output: census_data.json listing all q values and the count per prime.
"""

import hashlib
import json
import math
import sys

try:
    from sympy import factorint
    HAVE_SYMPY = True
except ImportError:
    HAVE_SYMPY = False
    print("WARNING: sympy not available, falling back to trial division only")


PRIMES = [47, 17, 5, 101, 257]
N_SEEDS = 50


def legendre_symbol(a, p):
    """Legendre symbol (a/p) using Euler's criterion: a^((p-1)/2) mod p."""
    a %= p
    if a == 0:
        return 0
    res = pow(a, (p - 1) // 2, p)
    if res == p - 1:
        return -1
    return res


def count_points_legendre(a, b, r):
    """#E(F_r) = r + 1 + sum_{x in F_r} legendre(x^3 + a*x + b, r)."""
    s = 0
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        s += legendre_symbol(rhs, r)
    return r + 1 + s


def count_points_bruteforce(a, b, r):
    """Brute-force count of affine points (x,y) with y^2 = x^3 + a*x + b over F_r,
    plus the point at infinity."""
    count = 1  # point at infinity
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        for y in range(r):
            if (y * y - rhs) % r == 0:
                count += 1
    return count


def is_prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def largest_prime_factor_trial(n):
    """Largest prime factor of n by trial division."""
    if n <= 1:
        return None
    orig = n
    largest = None
    d = 2
    while d * d <= n:
        while n % d == 0:
            largest = d
            n //= d
        d += 1 if d == 2 else 2  # after 2, only odd divisors
    if n > 1:
        largest = n
    return largest


def largest_prime_factor(n):
    """Largest prime factor: trial division, cross-checked by sympy.factorint when available."""
    q = largest_prime_factor_trial(n)
    if HAVE_SYMPY:
        fac = factorint(n)
        q_sym = max(fac.keys())
        if q != q_sym:
            raise ValueError(
                f"factor mismatch: trial={q}, sympy={q_sym} for n={n}, fac={fac}"
            )
    return q


def derive_ab(seed_counter, r):
    """Derive (a, b) deterministically from SHA-256 of the counter."""
    h = hashlib.sha256(str(seed_counter).encode()).digest()
    # Use 4 bytes for a, 4 bytes for b, reduce mod r
    a = int.from_bytes(h[0:4], "little") % r
    b = int.from_bytes(h[4:8], "little") % r
    return a, b


def discriminant_zero(a, b, r):
    """True if 4*a^3 + 27*b^2 ≡ 0 (mod r), i.e. singular curve."""
    return (4 * pow(a, 3, r) + 27 * pow(b, 2, r)) % r == 0


def run_census(r):
    """Run the 50-seed census for prime r. Returns list of seed records."""
    results = []
    counter = 0
    redraws = 0
    while len(results) < N_SEEDS:
        a, b = derive_ab(counter, r)
        counter += 1
        if discriminant_zero(a, b, r):
            redraws += 1
            continue

        # Point count via Legendre symbol sum
        N_leg = count_points_legendre(a, b, r)

        # Cross-check with brute force
        N_bf = count_points_bruteforce(a, b, r)
        if N_leg != N_bf:
            raise ValueError(
                f"Point count mismatch for r={r}, seed={len(results)}: "
                f"legendre={N_leg}, bruteforce={N_bf}, a={a}, b={b}"
            )

        N = N_leg
        q = largest_prime_factor(N)
        smooth = q * q < r

        results.append({
            "seed": len(results),
            "a": a,
            "b": b,
            "N": N,
            "q": q,
            "q2_lt_r": smooth,
            "sqrt_r": math.isqrt(r),
        })

    return results, counter, redraws


def main():
    all_results = {}
    total_smooth = 0

    for r in PRIMES:
        print(f"\n=== r = {r} ===")
        results, draws, redraws = run_census(r)
        smooth_count = sum(1 for s in results if s["q2_lt_r"])
        total_smooth += smooth_count

        for s in results:
            flag = "SMOOTH" if s["q2_lt_r"] else "     "
            print(
                f"  seed={s['seed']:2d} a={s['a']:3d} b={s['b']:3d} "
                f"N={s['N']:4d} q={s['q']:4d} q^2<r={flag}"
            )

        print(
            f"  smooth count: {smooth_count}/{N_SEEDS} "
            f"(fraction={smooth_count/N_SEEDS:.3f}), "
            f"draws={draws}, redraws={redraws}"
        )

        all_results[str(r)] = {
            "prime": r,
            "n_seeds": N_SEEDS,
            "smooth_count": smooth_count,
            "fraction": smooth_count / N_SEEDS,
            "draws": draws,
            "redraws": redraws,
            "seeds": results,
        }

    # Save census data
    with open("census_data.json", "w") as f:
        json.dump(all_results, f, indent=2)
    print("\n=== SUMMARY ===")
    for r in PRIMES:
        d = all_results[str(r)]
        print(
            f"  r={r}: {d['smooth_count']}/{N_SEEDS} smooth "
            f"(fraction={d['fraction']:.3f})"
        )
    print("\nSaved census_data.json")


if __name__ == "__main__":
    main()

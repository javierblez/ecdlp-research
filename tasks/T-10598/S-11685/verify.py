#!/usr/bin/env python3
"""
Independent verification of T-10598 census_data.json.

Re-computes everything from scratch:
  1. Re-derives (a,b) from SHA-256 counters, checking redraw-on-discriminant-zero
  2. Re-computes #E(F_r) by Legendre-symbol sum
  3. Cross-checks by brute-force point enumeration
  4. Re-computes largest prime factor q by trial division
  5. Cross-checks q with sympy.factorint
  6. Verifies q*q < r classification
  7. Asserts all counts match census_data.json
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


PRIMES = [47, 17, 5, 101, 257]
N_SEEDS = 50


def legendre_symbol(a, p):
    a %= p
    if a == 0:
        return 0
    res = pow(a, (p - 1) // 2, p)
    if res == p - 1:
        return -1
    return res


def count_points_legendre(a, b, r):
    s = 0
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        s += legendre_symbol(rhs, r)
    return r + 1 + s


def count_points_bruteforce(a, b, r):
    count = 1  # point at infinity
    for x in range(r):
        rhs = (x * x * x + a * x + b) % r
        for y in range(r):
            if (y * y - rhs) % r == 0:
                count += 1
    return count


def largest_prime_factor_trial(n):
    if n <= 1:
        return None
    largest = None
    d = 2
    while d * d <= n:
        while n % d == 0:
            largest = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        largest = n
    return largest


def derive_ab(counter, r):
    h = hashlib.sha256(str(counter).encode()).digest()
    a = int.from_bytes(h[0:4], "little") % r
    b = int.from_bytes(h[4:8], "little") % r
    return a, b


def discriminant_zero(a, b, r):
    return (4 * pow(a, 3, r) + 27 * pow(b, 2, r)) % r == 0


def main():
    with open("census_data.json") as f:
        data = json.load(f)

    errors = 0
    for r in PRIMES:
        key = str(r)
        entry = data[key]
        assert entry["prime"] == r, f"prime mismatch: {entry['prime']} != {r}"
        assert entry["n_seeds"] == N_SEEDS, f"n_seeds mismatch for r={r}"

        results = entry["seeds"]
        assert len(results) == N_SEEDS, f"expected {N_SEEDS} seeds for r={r}, got {len(results)}"

        counter = 0
        redraws = 0
        smooth_count = 0

        for i in range(N_SEEDS):
            # Re-derive (a,b) by advancing counter past any redraws
            while True:
                a, b = derive_ab(counter, r)
                counter += 1
                if not discriminant_zero(a, b, r):
                    break
                redraws += 1

            # Recompute point count by Legendre symbol
            N_leg = count_points_legendre(a, b, r)

            # Cross-check by brute force
            N_bf = count_points_bruteforce(a, b, r)
            if N_leg != N_bf:
                print(f"ERROR r={r} seed={i}: point count mismatch legendre={N_leg} bruteforce={N_bf}")
                errors += 1
                continue

            N = N_leg

            # Largest prime factor by trial division
            q = largest_prime_factor_trial(N)

            # Cross-check with sympy
            if HAVE_SYMPY:
                q_sym = max(factorint(N).keys())
                if q != q_sym:
                    print(f"ERROR r={r} seed={i}: q mismatch trial={q} sympy={q_sym} N={N}")
                    errors += 1
                    continue

            # q^2 < r check
            smooth = q * q < r
            if smooth:
                smooth_count += 1

            # Compare with stored data
            s = results[i]
            if s["a"] != a or s["b"] != b:
                print(f"ERROR r={r} seed={i}: (a,b) mismatch stored=({s['a']},{s['b']}) computed=({a},{b})")
                errors += 1
            if s["N"] != N:
                print(f"ERROR r={r} seed={i}: N mismatch stored={s['N']} computed={N}")
                errors += 1
            if s["q"] != q:
                print(f"ERROR r={r} seed={i}: q mismatch stored={s['q']} computed={q} N={N}")
                errors += 1
            if s["q2_lt_r"] != smooth:
                print(f"ERROR r={r} seed={i}: q2_lt_r mismatch stored={s['q2_lt_r']} computed={smooth}")
                errors += 1

        # Verify aggregate counts
        if entry["smooth_count"] != smooth_count:
            print(f"ERROR r={r}: smooth_count mismatch stored={entry['smooth_count']} computed={smooth_count}")
            errors += 1

        expected_fraction = smooth_count / N_SEEDS
        if abs(entry["fraction"] - expected_fraction) > 1e-12:
            print(f"ERROR r={r}: fraction mismatch stored={entry['fraction']} computed={expected_fraction}")
            errors += 1

        if entry["redraws"] != redraws:
            print(f"ERROR r={r}: redraws mismatch stored={entry['redraws']} computed={redraws}")
            errors += 1

        if entry["draws"] != counter:
            print(f"ERROR r={r}: draws mismatch stored={entry['draws']} computed={counter}")
            errors += 1

        print(f"r={r}: {smooth_count}/{N_SEEDS} smooth (fraction={expected_fraction:.3f}), "
              f"draws={counter}, redraws={redraws} -- VERIFIED")

    if errors:
        print(f"\nVERIFICATION FAILED with {errors} error(s)")
        sys.exit(1)
    else:
        print(f"\nALL {N_SEEDS * len(PRIMES)} seeds independently verified. census_data.json is correct.")


if __name__ == "__main__":
    main()

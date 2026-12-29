#!/usr/bin/env python3
"""
Compute multiplicative energy of nonzero x-coordinates on prime-order elliptic curves E(F_p).

Efficient version: pre-select (p, a, b) triples, use QR precomputation.
"""

import json
from collections import Counter
import time


def is_prime(n):
    """Simple deterministic primality test."""
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def get_primes_in_range(lo, hi):
    """Return list of primes in [lo, hi]."""
    primes = []
    for n in range(max(2, lo), hi + 1):
        if is_prime(n):
            primes.append(n)
    return primes


def count_points_with_qr(a, b, p, is_square):
    """Count #E(F_p) using precomputed quadratic residuosity table.
    is_square[x] = True if x is a nonzero square mod p, False if non-residue,
    is_square[0] = True.
    """
    count = 1  # point at infinity
    for x in range(p):
        val = (x**3 + a * x + b) % p
        if val == 0:
            count += 1  # y = 0 gives exactly one point
        elif is_square[val]:
            count += 2  # two y solutions
    return count


def compute_energy(X_star, p):
    """Compute E^×(X*) = #{(x1,x2,x3,x4) ∈ (X*)^4 : x1*x2 ≡ x3*x4 (mod p)}."""
    products = Counter()
    for x1 in X_star:
        for x2 in X_star:
            products[(x1 * x2) % p] += 1
    return sum(count ** 2 for count in products.values())


def build_qr_table(p):
    """Build quadratic residuosity table for F_p.
    is_square[v] = True if v is a square (including 0) mod p.
    """
    is_square = [False] * p
    for x in range(p):
        is_square[(x * x) % p] = True
    is_square[0] = True
    return is_square


def compute_X_star(a, b, p, is_square):
    """Compute X* = {x ∈ F_p^× : x^3+ax+b is a square (including 0)}."""
    X_star = set()
    for x in range(1, p):  # skip x=0
        val = (x**3 + a * x + b) % p
        if val == 0:
            X_star.add(x)  # x^3+ax+b ≡ 0, so (x,0) is a point
        elif is_square[val]:
            X_star.add(x)  # Legendre symbol = 1 (residue)
    return X_star


def find_prime_order_curves(min_p=200, max_p=3000, num_curves=8, max_tries_per_prime=30):
    """
    Find prime-order elliptic curves: one curve per prime, mix of j=0 and j≠0.
    Tries at most max_tries_per_prime (a, b) pairs per prime.
    """
    curves = []
    primes = get_primes_in_range(min_p, max_p)

    # Pre-select: try primes p ≡ 2 mod 3 for j=0 curves first
    # (for y^2 = x^3 + b, the order depends on p mod 3)
    # And primes p ≡ 1 mod 3 or p ≡ 3 mod 4 for j≠0 curves

    tried_primes = set()
    idx = 0

    while len(curves) < num_curves and idx < len(primes):
        p = primes[idx]
        idx += 1
        tried_primes.add(p)

        # Build QR table for this p (cost: O(p))
        is_square = build_qr_table(p)

        # Strategy 1: try j=0 curves (a=0) - these are y^2 = x^3 + b
        if len(curves) < num_curves:
            # Try several b values
            for trial_b in range(1, min(p, 50)):
                b = trial_b
                # discriminant: 4*0 + 27*b^2 ≠ 0 mod p (true since b ≠ 0 and p > 3)
                n = count_points_with_qr(0, b, p, is_square)
                if is_prime(n):
                    X_star = compute_X_star(0, b, p, is_square)
                    curves.append((p, 0, b, n, X_star, "j=0"))
                    print(f"Found j=0: p={p}, a=0, b={b}, #E={n}, |X*|={len(X_star)}")
                    break  # one curve per prime

        # Strategy 2: try j≠0 curves (a≠0)
        if len(curves) < num_curves:
            # Try small a values with various b
            found = False
            for a_val in range(1, min(p, 15)):
                if found:
                    break
                for trial_b in range(0, min(p, 10)):
                    b = trial_b
                    disc = (4 * pow(a_val, 3, p) + 27 * pow(b, 2, p)) % p
                    if disc == 0:
                        continue
                    n = count_points_with_qr(a_val, b, p, is_square)
                    if is_prime(n):
                        X_star = compute_X_star(a_val, b, p, is_square)
                        curves.append((p, a_val, b, n, X_star, "j≠0"))
                        found = True
                        print(f"Found j≠0: p={p}, a={a_val}, b={b}, #E={n}, |X*|={len(X_star)}")
                        break
            if not found:
                # Try a few more a values
                for a_val in range(15, min(p, 40), 5):
                    if found:
                        break
                    for trial_b in range(0, min(p, 5)):
                        b = trial_b
                        disc = (4 * pow(a_val, 3, p) + 27 * pow(b, 2, p)) % p
                        if disc == 0:
                            continue
                        n = count_points_with_qr(a_val, b, p, is_square)
                        if is_prime(n):
                            X_star = compute_X_star(a_val, b, p, is_square)
                            curves.append((p, a_val, b, n, X_star, "j≠0"))
                            found = True
                            print(f"Found j≠0: p={p}, a={a_val}, b={b}, #E={n}, |X*|={len(X_star)}")
                            break

        # Strategy 3: if still need more, try random(ish) a, b pairs
        if len(curves) < num_curves:
            # Try some specific (a, b) combinations
            for a_val, trial_b in [(1, 2), (2, 1), (1, 3), (3, 1), (2, 3), (3, 2)]:
                if len(curves) >= num_curves:
                    break
                b = trial_b
                if b >= p or a_val >= p:
                    continue
                disc = (4 * pow(a_val, 3, p) + 27 * pow(b, 2, p)) % p
                if disc == 0:
                    continue
                n = count_points_with_qr(a_val, b, p, is_square)
                if is_prime(n):
                    X_star = compute_X_star(a_val, b, p, is_square)
                    curves.append((p, a_val, b, n, X_star, "j≠0"))
                    print(f"Found j≠0: p={p}, a={a_val}, b={b}, #E={n}, |X*|={len(X_star)}")

    print(f"\nChecked {len(tried_primes)} primes, found {len(curves)} prime-order curves")
    return curves


def main():
    print("=" * 60)
    print("Finding prime-order elliptic curves (efficient search)...")
    print("=" * 60)

    start_time = time.time()

    curves = find_prime_order_curves(200, 3000, 8)

    if len(curves) < 8:
        print(f"WARNING: Only found {len(curves)} prime-order curves out of 8 requested")

    print("\n" + "=" * 60)
    print("Computing multiplicative energy for each curve...")
    print("=" * 60)

    results = []
    for p, a, b, n, X_star, curve_type in curves:
        E = compute_energy(X_star, p)
        X_star_size = len(X_star)
        leading_term = (X_star_size ** 4) / (p - 1)
        residual = abs(E - leading_term) / (p ** 2)

        if a % p == 0:
            curve_type = "j=0"
        else:
            curve_type = "j≠0"

        results.append({
            "p": p,
            "a": a,
            "b": b,
            "n": n,
            "|X*|": X_star_size,
            "E^×(X*)": E,
            "|X*|^4/(p-1)": leading_term,
            "residual_over_p2": residual,
            "curve_type": curve_type,
        })

        print(f"Curve p={p} ({curve_type}): |X*|={X_star_size}, E^×={E}, "
              f"|X*|^4/(p-1)={leading_term:.6f}, residual/p^2={residual:.10f}")

    # Compute summary statistics
    residuals = [r["residual_over_p2"] for r in results]
    avg_residual = sum(residuals) / len(residuals)
    max_residual = max(residuals)

    print("\n" + "=" * 60)
    print("Summary")
    print("=" * 60)
    for r in results:
        print(f"  p={r['p']} ({r['curve_type']}): residual = {r['residual_over_p2']:.6e}")
    print(f"  Average residual: {avg_residual:.6e}")
    print(f"  Max residual: {max_residual:.6e}")

    # Check hypothesis support
    supports = all(r["residual_over_p2"] < 1.0 for r in results)
    print(f"  Supports hypothesis (residual < 1): {supports}")

    elapsed = time.time() - start_time
    print(f"  Total time: {elapsed:.1f}s")

    # Output JSON result (must be last stdout line or prefixed with ECDLP_RESULT_JSON:)
    output = {
        "curves": results,
        "verification": {
            "supports_hypothesis": supports,
            "num_curves": len(results),
            "prime_order_curves": [r["p"] for r in results]
        }
    }
    print(json.dumps(output))


if __name__ == "__main__":
    main()
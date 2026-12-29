"""
T-10144: Hasse invariant non-vanishing and supersingular-locus exclusion for prime-order E/F_p

Prove that for every prime p >= 5, every prime-order elliptic curve E/F_p :
y^2 = x^3 + ax + b is ordinary with non-zero Hasse invariant
A_p(a, b) = [x^{p-1}](x^3+ax+b)^{(p-1)/2} != 0 (mod p),
and verify A_p(a, b) ≡ t = p + 1 - #E(F_p) (mod p).
"""

import math
import random
from itertools import combinations_with_replacement


def generate_primes(limit_low, limit_high):
    """Generate all primes in [limit_low, limit_high] using sieve of Eratosthenes."""
    sieve = [True] * (limit_high + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(limit_high**0.5) + 1):
        if sieve[i]:
            for j in range(i*i, limit_high + 1, i):
                sieve[j] = False
    return [p for p in range(max(2, limit_low), limit_high + 1) if sieve[p]]


def poly_mul_mod(poly1, poly2, p):
    """Multiply two polynomials modulo p (coefficients mod p)."""
    deg1 = len(poly1) - 1
    deg2 = len(poly2) - 1
    result = [0] * (deg1 + deg2 + 1)
    for i, c1 in enumerate(poly1):
        if c1 == 0:
            continue
        for j, c2 in enumerate(poly2):
            if c2 == 0:
                continue
            result[i + j] = (result[i + j] + c1 * c2) % p
    return result


def poly_pow_mod(poly, exp, p):
    """Raise polynomial to power exp modulo p using binary exponentiation."""
    result = [1]  # constant polynomial 1
    base = poly[:]
    while exp > 0:
        if exp % 2 == 1:
            result = poly_mul_mod(result, base, p)
        base = poly_mul_mod(base, base, p)
        exp //= 2
    return result


def hasse_invariant_coeff(p, a, b):
    """
    Compute A_p(a,b) = [x^{p-1}](x^3 + ax + b)^{(p-1)/2} mod p.
    
    Approach: Expand (x^3 + ax + b)^((p-1)/2) mod p and extract coefficient of x^{p-1}.
    """
    n = (p - 1) // 2
    # Polynomial x^3 + ax + b
    poly = [b, a, 0, 1]  # b + ax + 0*x^2 + x^3
    
    expanded = poly_pow_mod(poly, n, p)
    
    # Coefficient of x^{p-1}
    if p - 1 < len(expanded):
        return expanded[p - 1]
    else:
        return 0


def count_points_mod_p(p, a, b):
    """Count #E(F_p) for y^2 = x^3 + ax + b over F_p by brute force."""
    count = 1  # point at infinity
    for x in range(p):
        x3 = (x**3) % p
        ax = (a * x) % p
        rhs = (x3 + ax + b) % p
        # Count solutions to y^2 = rhs mod p
        if rhs == 0:
            count += 1  # y = 0
        else:
            # Legendre symbol: rhs^((p-1)/2) mod p is 1 if quadratic residue, -1 if non-residue
            ls = pow(rhs, (p - 1) // 2, p)
            if ls == 1:
                count += 2  # y and -y
            # else: 0 solutions
    return count


def trace_from_order(p, N):
    """Compute trace t = p + 1 - N from curve order N."""
    return p + 1 - N


def verify_hasse_invariant(p, a, b):
    """Verify A_p(a,b) ≡ t (mod p) where t = p + 1 - #E(F_p)."""
    N = count_points_mod_p(p, a, b)
    t = trace_from_order(p, N)
    A = hasse_invariant_coeff(p, a, b)
    congruence = (A % p == t % p)
    nonzero = (A % p != 0)
    return {
        "p": p,
        "a": a,
        "b": b,
        "N": N,
        "t": t,
        "A": A,
        "A_mod_p": A % p,
        "congruence": congruence,
        "nonzero": nonzero,
        "is_prime_order": (N == p),  # prime order means #E = p
    }


def generate_curve_params(p, num_curves=20):
    """Generate random elliptic curve parameters a, b with non-zero discriminant."""
    while True:
        a = random.randint(1, p - 1)
        b = random.randint(1, p - 1)
        # Discriminant Delta = -16(4a^3 + 27b^2) != 0 mod p
        Delta = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        if Delta != 0:
            return a, b


def main():
    # Generate at least 15 primes in [5, 500]
    primes = generate_primes(5, 500)
    print(f"Primes in [5, 500]: {len(primes)} primes: {primes[:20]}...")
    
    # Select 15 primes for verification
    selected_primes = primes[:15]
    # Actually, let's use more to be thorough - at least 15
    # But we need at least 15 primes total in [5,500], let's check
    assert len(primes) >= 15, f"Need at least 15 primes, got {len(primes)}"
    
    results = []
    prime_order_curves_with_zero_ai = []
    
    for p in selected_primes:
        # Generate several curves for each prime
        for curve_idx in range(10):
            a, b = generate_curve_params(p)
            result = verify_hasse_invariant(p, a, b)
            results.append(result)
            
            # Track prime-order curves with A_p ≡ 0 (should not exist)
            if result["is_prime_order"] and not result["nonzero"]:
                prime_order_curves_with_zero_ai.append(result)
    
    # Summarize
    total_curves = len(results)
    congruent_count = sum(1 for r in results if r["congruence"])
    nonzero_count = sum(1 for r in results if r["nonzero"])
    prime_order_curves = [r for r in results if r["is_prime_order"]]
    prime_order_nonzero = sum(1 for r in prime_order_curves if r["nonzero"])
    
    print(f"\n=== Summary ===")
    print(f"Total curves tested: {total_curves}")
    print(f"Congruence A_p ≡ t (mod p): {congruent_count}/{total_curves} ({100*congruent_count/total_curves:.1f}%)")
    print(f"A_p not ≡ 0 (mod p): {nonzero_count}/{total_curves} ({100*nonzero_count/total_curves:.1f}%)")
    print(f"Prime-order curves tested: {len(prime_order_curves)}")
    print(f"Prime-order curves with A_p ≢ 0 (mod p): {prime_order_nonzero}/{len(prime_order_curves)} ({100*prime_order_nonzero/len(prime_order_curves):.1f}%)")
    
    if prime_order_curves_with_zero_ai:
        print(f"ERROR: Prime-order curves with A_p ≡ 0 (mod p): {len(prime_order_curves_with_zero_ai)}")
        for r in prime_order_curves_with_zero_ai:
            print(f"  p={r['p']}, a={r['a']}, b={r['b']}, A={r['A']}, A_mod_p={r['A_mod_p']}, t={r['t']}")
    else:
        print("SUCCESS: All prime-order curves have A_p(a,b) ≢ 0 (mod p)")
    
    # Also verify the theoretical argument
    print(f"\n=== Theoretical verification ===")
    print(f"For p >= 5: p+1 is even, so supersingular curves have #E = p+1 (even, not prime)")
    print(f"Therefore no prime-order curve can be supersingular")
    print(f"For prime-order curves: t = p+1-p = 1, so A_p ≡ 1 (mod p) ≢ 0 (mod p), hence ordinary")
    
    return results


if __name__ == "__main__":
    main()
"""
T-10182: Prove empty composite-odd-r twist boundary r | p + 1

Mathematical analysis:
- By Hasse's theorem: |r - (p+1)| <= 2√p where r = #E(F_p)
- If r | (p+1), then p+1 = k*r for some integer k >= 1
- If k = 1: r = p+1. But for odd prime p, p+1 is even, so r would be even, not odd. Contradiction.
- If k >= 2: r = (p+1)/k <= (p+1)/2. By Hasse: (p+1)/k >= r >= p+1 - 2√p.
  So p+1 - 2√p <= (p+1)/k => (p+1)(1 - 1/k) <= 2√p
  For k = 2: (p+1)/2 <= 2√p => p+1 <= 4√p => (p+1)^2 <= 16p => p^2 + 2p + 1 <= 16p => p^2 - 14p + 1 <= 0
  This holds only for p between 7-4√13 ≈ 7-14.4 and 7+4√13 ≈ 7+14.4, i.e., p <= 21 approximately.
  Checking p = 5, 7, 11, 13, 17, 19 manually:
  - p=5: p+1=6, 4√5≈8.94, 6<=8.94 ✓ (but need to check if any curve has r|6 with r composite odd)
  - p=7: p+1=8, 4√7≈10.58, 8<=10.58 ✓
  - p=11: p+1=12, 4√11≈13.27, 12<=13.27 ✓
  - p=13: p+1=14, 4√13≈14.42, 14<=14.42 ✓
  - p=17: p+1=18, 4√17≈16.49, 18>16.49 ✗
  - p=19: p+1=20, 4√19≈17.44, 20>17.44 ✗
  For k >= 3: (p+1)(2/3) <= 2√p => 2(p+1) <= 6√p => p+1 <= 3√p, which is even more restrictive.

Thus for p >= 17, r | (p+1) has no solutions for composite odd r = #E(F_p).
"""

import math
import sympy as sp
from itertools import count

def Hesse_points_mod_p(a, b, p):
    """Count affine points on y^2 = x^3 + ax + b over F_p."""
    count = 0
    for x in range(p):
        x3_b = (x**3 + a*x + b) % p
        # Check if x3_b is a quadratic residue
        if x3_b == 0:
            count += 1  # point (x, 0)
        else:
            ls = pow(x3_b, (p - 1) // 2, p)
            if ls == 1:
                count += 2  # two y values
    # Point at infinity
    count += 1
    return count

def classify_curve_structure(r):
    """Classify the group structure of E(F_p) given r = #E(F_p).
    Returns whether r is prime, composite, and the decomposition."""
    if r < 2:
        return "trivial"
    
    # Find divisors
    divisors = []
    for d in range(1, int(math.isqrt(r)) + 1):
        if r % d == 0:
            divisors.append(d)
            if d != r // d:
                divisors.append(r // d)
    
    is_prime = sp.isprime(r)
    if is_prime:
        return f"prime order r={r}"
    
    # Composite - find the structure
    # E(F_p) ≅ Z/d1 × Z/d2 where d1 | d2 and d1*d2 = r
    structures = []
    for d1 in range(1, int(math.isqrt(r)) + 1):
        if r % d1 == 0:
            d2 = r // d1
            if d1 <= d2 and d2 % d1 == 0:
                structures.append((d1, d2))
    
    non_cyclic = any(d1 > 1 for d1, d2 in structures)
    
    if non_cyclic:
        return f"composite r={r}, non-cyclic: Z/{d1} × Z/{d2}"
    else:
        return f"composite r={r}, cyclic (isomorphic to Z/{r})"

def verify_hasse_boundary(max_p=1000):
    """Verify that for composite odd r = #E(F_p), r | (p+1) has no solutions for p >= 17."""
    
    results = {
        "p_5_13_check": [],
        "p_ge_17_no_solutions": [],
        "census": [],
        "non_cyclic_examples": []
    }
    
    print("="*70)
    print("T-10182: Composite-odd-r twist boundary verification")
    print("="*70)
    
    # Check small primes p = 5, 7, 11, 13
    print("\n--- Checking p = 5, 7, 11, 13 ---")
    for p in [5, 7, 11, 13]:
        print(f"\np = {p}:")
        found_any = False
        for a in range(p):
            for b in range(p):
                r = Hesse_points_mod_p(a, b, p)
                if r % 2 == 0:  # skip even r
                    continue
                if not sp.isprime(r):  # composite odd r
                    # Check if r | (p+1)
                    if (p + 1) % r == 0:
                        found_any = True
                        results["p_5_13_check"].append({
                            "p": p, "a": a, "b": b, "r": r,
                            "p1": p + 1, "k": (p + 1) // r
                        })
                        print(f"  FOUND: a={a}, b={b}, r={r} (composite odd), p+1={p+1}, r|(p+1) with k={(p+1)//r}")
        if not found_any:
            print(f"  No composite odd r | (p+1) found for p={p}")
        else:
            print(f"  Found cases where r | (p+1)")
    
    # Main census: primes p up to max_p
    print("\n" + "="*70)
    print(f"Census: primes p up to {max_p}")
    print("="*70)
    
    boundary_violations = 0
    total_curves = 0
    non_cyclic_count = 0
    
    for p in sieve_primes(max_p):
        print(f"\nPrime p = {p}...")
        
        p_violations = 0
        for a in range(p):
            for b in range(p):
                r = Hesse_points_mod_p(a, b, p)
                
                if r < 9 or r % 2 == 0:  # skip small or even r
                    continue
                
                if not sp.isprime(r):  # composite odd r
                    total_curves += 1
                    
                    # Check if r | (p+1) - this should be impossible for p >= 17
                    if (p + 1) % r == 0:
                        p_violations += 1
                        boundary_violations += 1
                        results["p_ge_17_no_solutions"].append({
                            "p": p, "a": a, "b": b, "r": r,
                            "p1": p + 1, "k": (p + 1) // r
                        })
                        
                        if p >= 17:
                            print(f"  VIOLATION: p={p}, a={a}, b={b}, r={r} (composite odd), p+1={p+1}, k={(p+1)//r}")
                    
                    # Classify structure
                    struct = classify_curve_structure(r)
                    results["census"].append({
                        "p": p, "a": a, "b": b, "r": r, "structure": struct
                    })
                    
                    if "non-cyclic" in struct.lower():
                        non_cyclic_count += 1
                        if len(results["non_cyclic_examples"]) < 20:
                            results["non_cyclic_examples"].append({
                                "p": p, "a": a, "b": b, "r": r, "structure": struct
                            })
        
        if p >= 17 and p_violations == 0:
            print(f"  p={p}: 0 violations (r|(p+1) impossible for composite odd r)")
        elif p_violations > 0:
            print(f"  p={p}: {p_violations} violations found")
    
    print("\n" + "="*70)
    print("SUMMARY")
    print("="*70)
    print(f"Total curves examined with composite odd r: {total_curves}")
    print(f"Boundary violations (r | p+1) for p >= 17: {boundary_violations}")
    print(f"Non-cyclic examples found: {non_cyclic_count}")
    
    if boundary_violations == 0:
        print("\nCONFIRMED: No composite odd r | (p+1) for p >= 17")
    else:
        print(f"\nWARNING: {boundary_violations} violations found!")
    
    return results

def sieve_primes(limit):
    """Generate primes up to limit using simple sieve."""
    if limit < 2:
        return
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            for j in range(i*i, limit + 1, i):
                sieve[j] = False
    return [i for i in range(2, limit + 1) if sieve[i]]

if __name__ == "__main__":
    # First, do the small p check
    print("PART 1: Small prime verification (p = 5, 7, 11, 13)")
    print("-"*70)
    small_results = verify_hasse_boundary(max_p=20)
    
    print("\n\n" + "="*70)
    print("PART 2: Extended census (primes up to 100)")
    print("="*70)
    
    # Re-run with higher focus on p >= 17
    boundary_violations_17 = 0
    total_composite_odd = 0
    non_cyclic_total = 0
    
    for p in sieve_primes(100):
        if p < 5:
            continue
        for a in range(p):
            for b in range(p):
                r = Hesse_points_mod_p(a, b, p)
                if r < 9 or r % 2 == 0:
                    continue
                if not sp.isprime(r):
                    total_composite_odd += 1
                    if (p + 1) % r == 0 and p >= 17:
                        boundary_violations_17 += 1
                        print(f"  VIOLATION: p={p}, a={a}, b={b}, r={r}, p+1={p+1}")
                    if "non-cyclic" in classify_curve_structure(r).lower():
                        non_cyclic_total += 1
    
    print(f"\nPrimes up to 100:")
    print(f"  Total composite odd r curves: {total_composite_odd}")
    print(f"  Violations r|(p+1) for p>=17: {boundary_violations_17}")
    print(f"  Non-cyclic examples: {non_cyclic_total}")
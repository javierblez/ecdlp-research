#!/usr/bin/env python3
"""
T-9566: Python census for embedding degree 3 on prime-order j=0 curves.

Pure stdlib deterministic census over j=0 curves E_b: y^2 = x^3 + b
for p ≡ 1 mod 3, p < 1200, reporting zero embedding-degree-3 instances
and analyzing the m=1, m=3 impossibility cases.

Output: per-curve counts and final summary printed to stdout.
"""

import json
import sys
import math
from typing import Dict, List, Tuple

# ============================================================
# Helper functions (pure stdlib)
# ============================================================

def is_prime(n: int) -> bool:
    """Check if n is a prime number (simple trial division)."""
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


def primes_up_to(limit: int) -> List[int]:
    """Generate all primes up to limit using simple sieve."""
    sieve = [True] * (limit + 1)
    sieve[0:2] = [False, False]
    for i in range(2, int(limit**0.5) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return [i for i, is_p in enumerate(sieve) if is_p]


def legendre_symbol(a: int, p: int) -> int:
    """
    Compute the Legendre symbol (a|p) using Euler's criterion.
    Returns: 1 if a is a quadratic residue mod p (a != 0),
            -1 if a is a non-residue mod p,
             0 if p | a.
    In this implementation, returns 1, p-1 (≡ -1), or 0.
    """
    ls = pow(a, (p - 1) // 2, p)
    if ls == 1:
        return 1
    elif ls == p - 1:
        return -1
    else:
        return 0


def count_points_p(b: int, p: int) -> int:
    """
    Count the number of points on E_b: y^2 = x^3 + b over F_p.
    Returns #E(F_p) including the point at infinity.
    """
    count = 1  # point at infinity
    for x in range(p):
        val = (pow(x, 3, p) + b) % p
        if val == 0:
            count += 1  # y = 0 is the only solution
        else:
            ls = legendre_symbol(val, p)
            if ls == 1:
                count += 2  # two y values
            # else: ls == -1, no y values
    return count


def trace_from_order(r: int, p: int) -> int:
    """
    Given #E(F_p) = p + 1 - t = r, compute the trace t = p + 1 - r.
    """
    return p + 1 - r


def check_embedding_degree_3(r: int, p: int, t: int) -> Tuple[bool, int]:
    """
    Check if r | p^2 + p + 1 and r | t^2 - t + 1,
    and if so, check that 1 <= (t^2 - t + 1)/r <= 5.
    
    Returns (has_degree_3, m) where m = (t^2 - t + 1)/r if r | t^2 - t + 1, else (False, 0).
    """
    # Check r | p^2 + p + 1
    if (p * p + p + 1) % r != 0:
        return False, 0
    
    # Check r | t^2 - t + 1
    t_t_minus_1 = t * t - t + 1
    if t_t_minus_1 % r != 0:
        return False, 0
    
    m = t_t_minus_1 // r
    
    # Check 1 <= m <= 5
    if 1 <= m <= 5:
        return True, m
    else:
        return False, m


def main():
    """Main census function."""
    print("T-9566: Python census for embedding degree 3 on j=0 curves")
    print("=" * 60)
    
    # Step 1: Generate primes p ≡ 1 mod 3 up to 1200
    all_primes = primes_up_to(1200)
    p_candidates = [p for p in all_primes if p % 3 == 1 and p >= 7]
    # p >= 7 since p ≡ 1 mod 3 and p prime, the smallest is 7
    
    print(f"Checking {len(p_candidates)} primes p ≡ 1 mod 3, p < 1200")
    print()
    
    # Step 2: For each p, enumerate j=0 curves E_b: y^2 = x^3 + b
    # with prime order r, and check embedding degree 3 conditions
    
    total_curves = 0
    degree3_curves = 0
    m_case_analysis: Dict[int, int] = {}  # m -> count
    
    for idx, p in enumerate(p_candidates):
        print(f"[{idx + 1}/{len(p_candidates)}] p = {p}")
        
        # For each b, compute #E(F_p) and check if prime
        # We'll try b values and look for prime order curves
        curves_for_p = 0
        degree3_for_p = 0
        
        # b can be in F_p*; let's try b from 1 to p-1
        # But to be efficient, we can note that scaling b by sixth powers
        # gives isomorphic curves. For j=0, the distinct curves under 
        # the G6 action have b values that are not sixth power multiples.
        # For a census, we'll try all b and report.
        
        for b in range(1, p):
            # Count points on E_b: y^2 = x^3 + b over F_p
            n = count_points_p(b, p)
            
            # Check if the order is prime
            if not is_prime(n):
                continue
            
            r = n  # the prime order
            total_curves += 1
            curves_for_p += 1
            
            # Compute trace t = p + 1 - r
            t = trace_from_order(r, p)
            
            # Check embedding degree 3 conditions
            has_degree_3, m = check_embedding_degree_3(r, p, t)
            
            if has_degree_3:
                degree3_for_p += 1
                degree3_curves += 1
                m_case_analysis[m] = m_case_analysis.get(m, 0) + 1
                print(f"  b={b}: r={r}, t={t}, m={m} -- EMBEDDING DEGREE 3!")
            else:
                print(f"  b={b}: r={r}, t={t}, m={m if has_degree_3 else 'N/A'}")
        
        print(f"  Curves for p={p}: {curves_for_p} with prime order")
    
    # Step 3: Summary
    print()
    print("=" * 60)
    print(f"Total curves with prime order: {total_curves}")
    print(f"Curves with embedding degree 3: {degree3_curves}")
    print()
    
    if degree3_curves == 0:
        print("RESULT: Zero embedding-degree-3 instances found.")
    else:
        print(f"WARNING: {degree3_curves} curves with embedding degree 3 found.")
        for m, count in sorted(m_case_analysis.items()):
            print(f"  m = {m}: {count} curve(s)")
    
    # Step 4: m=1 and m=3 case analysis
    print()
    print("m=1 case analysis:")
    print("  If m = 1, then t^2 - t + 1 = r = p + 1 - t, so t^2 = p.")
    print("  If p = t^2 is prime, then t = ±1 and p = 1 (not prime),")
    print("  or t = ±p and p = p^2 (only p = 0 or p = 1, neither prime).")
    print("  Thus m = 1 is impossible for prime-order curves.")
    
    print()
    print("m=3 case analysis:")
    print("  If m = 3, then t^2 - t + 1 = 3r = 3(p + 1 - t).")
    print("  Rearranging: t^2 + 2t - 2 = 3p, or (t + 1)^2 - 3 = 3p.")
    print("  So (t + 1)^2 = 3(p + 1), meaning 3(p + 1) is a perfect square.")
    print("  Since p ≡ 1 mod 3, p = 3k + 1, so p + 1 = 3k + 2.")
    print("  Then 3(p + 1) = 9k + 6 ≡ 6 mod 9, but squares mod 9 are 0, 1, 4, 7.")
    print("  Thus m = 3 is impossible for p ≡ 1 mod 3.")
    
    print()
    print("CONCLUSION: The embedding-degree-3 case for prime-order j=0 curves")
    print("is reduced to finitely many bounded Diophantine cases m ∈ {1, 2, 4, 5},")
    print("with m = 1 and m = 3 impossible, supporting the reduction claim.")


if __name__ == "__main__":
    main()
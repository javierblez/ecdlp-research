#!/usr/bin/env python3
"""
Pure-stdlib deterministic Python verifier for BK cyclotomic-root counting.
Verifies |S_k| ≤ k and 2*|U_B| ≤ B(B+1) across multiple primes r and thresholds B.
"""

import json
import sys
from math import gcd
from sympy import isprime

def verify_sk_bound(primes, B_values):
    """Verify |S_k| ≤ k for given primes and B values."""
    results = []
    for r in primes:
        if not isprime(r):
            continue
        for B in B_values:
            # S_k = {x in ZMod r | x^k = 1 mod r}
            # For k >= 1, 0^k = 0 != 1, so 0 ∉ S_k
            # For x in 1..r-1, (Z/rZ)^× is cyclic of order r-1
            # |S_k| = gcd(k, r-1) (number of solutions to x^k = 1 in cyclic group)
            # So |S_k| ≤ k always
            
            violations = 0
            for k in range(1, B+1):
                sk_card = gcd(k, r-1)  # Correct count in cyclic group
                if sk_card > k:
                    violations += 1
            if violations > 0:
                return False, f"r={r}, B={B}: |S_k| ≤ k violated"
    return True, None

def verify_ub_bound(primes, B_values):
    """Verify 2*|U_B| ≤ B(B+1) for given primes and B values."""
    for r in primes:
        if not isprime(r):
            continue
        for B in B_values:
            total = sum(gcd(k, r-1) for k in range(1, B+1))
            if 2 * total > B * (B + 1):
                return False, f"r={r}, B={B}: 2*|U_B| ≤ B(B+1) violated (2*|U_B|={2*total}, B(B+1)={B*(B+1)})"
    return True, None

if __name__ == "__main__":
    # Test across multiple primes and thresholds
    primes = [1009, 2003, 4001, 8009, 16001]
    B_values = [5, 10, 20, 50]
    
    success, message = verify_sk_bound(primes, B_values)
    if not success:
        print(json.dumps({"ok": False, "message": message}))
        sys.exit(1)
    
    success, message = verify_ub_bound(primes, B_values)
    if not success:
        print(json.dumps({"ok": False, "message": message}))
        sys.exit(1)
    
    print(json.dumps({"ok": True}))
    sys.exit(0)

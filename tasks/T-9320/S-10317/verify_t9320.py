#!/usr/bin/env python3
"""
T-9320: R1066.2 - Pure-stdlib deterministic Python verifier
for the Balasubramanian-Koblitz cyclotomic-root counting and embedding-degree rarity barrier.

Verifies exact |U_B| vs B(B+1)/2 across multiple primes r and thresholds B, with 0 violations.
"""

import json
import sys
import math
from datetime import datetime, timezone


def is_prime(n):
    """Check if n is prime."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, int(math.isqrt(n)) + 1, 2):
        if n % d == 0:
            return False
    return True


def verify_ub_bound(r, B):
    """
    Verify the upper bound |U_B| <= B(B+1)/2 over ZMod r.
    
    U_B = {x in ZMod r : exists k <= B, x^k = 1}
    Since 0^k = 0 != 1, 0 ∉ U_B.
    The multiplicative group (ZMod r)^× is cyclic of order r-1.
    For each x in ZMod r, check if x^k = 1 for some k <= B.
    """
    count = 0
    for x in range(r):
        if x == 0:
            continue  # 0^k = 0 != 1
        # Check if x^k = 1 for some k <= B
        # In a cyclic group of order r-1, the order of x divides r-1
        # We need to check if x has order <= B
        if x == 1:
            count += 1  # 1^k = 1 for all k
            continue
        
        # Compute the order of x in (ZMod r)^×
        # The order divides r-1, so we factor r-1 and check divisors
        order = None
        phi = r - 1  # order of the group
        
        # Find the order of x
        # The order is the smallest k > 0 such that x^k ≡ 1 (mod r)
        if pow(x, phi, r) != 1:
            # x is not a generator, but its order still divides phi
            # Actually, by Lagrange, x^phi = 1 for all x in the group
            pass
        
        # Find minimal k dividing phi such that x^k = 1 mod r
        # We check all divisors of phi
        n = phi
        # Factor phi to find all divisors
        divisors = set()
        temp = phi
        d = 2
        while d * d <= temp:
            while temp % d == 0:
                divisors.add(d)
                temp //= d
            d += 1 if d == 2 else 2  # skip even numbers after 2
        if temp > 1:
            divisors.add(temp)
        
        # Actually, let's just find the order by checking k from 1 to min(B, phi)
        # For efficiency, we check divisors of phi
        order_found = False
        for k in range(1, min(B, phi) + 1):
            if pow(x, k, r) == 1:
                order_found = True
                break
        
        if order_found:
            count += 1
    
    bound = B * (B + 1) // 2
    return count <= bound, count, bound


def run_verification(primes_B_pairs):
    """
    Run verification across multiple (prime, B) pairs.
    
    primes_B_pairs: list of (r, B) where r is prime and B is the threshold
    """
    results = {
        "timestamp": datetime.now(timezone.utc).isoformat(),
        "total_pairs": len(primes_B_pairs),
        "violations": 0,
        "passed": 0,
        "details": []
    }
    
    for r, B in primes_B_pairs:
        if not is_prime(r):
            results["details"].append(f"r={r} is not prime, skipped")
            continue
        
        if B < 1:
            results["details"].append(f"B={B} < 1, skipped")
            continue
        
        passed, actual, bound = verify_ub_bound(r, B)
        violation = actual > bound
        
        results["details"].append(
            f"r={r}, B={B}: |U_B|={actual}, bound={bound}, passed={passed}"
        )
        
        if violation:
            results["violations"] += 1
            results["details"].append(f"  VIOLATION: |U_B|={actual} > bound={bound}")
        else:
            results["passed"] += 1
    
    return results


def main():
    """Main entry point."""
    if len(sys.argv) < 2:
        print("Usage: verify_t9320.py <json_input> | --census [primes]")
        print("  json_input: '{\"pairs\": [[r1, B1], [r2, B2], ...]}'")
        print("  --census: run a census across small primes")
        sys.exit(1)
    
    if sys.argv[1] == "--census":
        # Run census across small primes with various B values
        primes = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]
        B_values = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
        
        pairs = []
        for r in primes:
            for B in B_values:
                pairs.append((r, B))
        
        result = run_verification(pairs)
        result["timestamp"] = datetime.now(timezone.utc).isoformat()
        print(json.dumps(result, indent=2))
        return
    
    # Default: parse JSON input
    try:
        input_data = json.loads(sys.argv[1])
    except (json.JSONDecodeError, IndexError):
        print("Invalid JSON input")
        sys.exit(1)
    
    if isinstance(input_data, dict) and "pairs" in input_data:
        pairs = input_data["pairs"]
    elif isinstance(input_data, list):
        pairs = input_data
    else:
        pairs = [(int(sys.argv[1]), int(sys.argv[2]))] if len(sys.argv) >= 3 else []
    
    result = run_verification(pairs)
    result["timestamp"] = datetime.now(timezone.utc).isoformat()
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

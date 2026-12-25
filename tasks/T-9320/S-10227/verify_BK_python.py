#!/usr/bin/env python3
"""
Python verifier for T-9320: Balasubramanian-Koblitz rarity barrier.
Verifies exact |U_B| vs B(B+1)/2 across multiple primes r and thresholds B.
"""

import sys
import json
import math


def multiplicative_order(x: int, r: int) -> int:
    """Compute the multiplicative order of x mod r."""
    if x % r == 0:
        raise ValueError(f"{x} is not coprime to {r}")
    order = r - 1
    n = r - 1
    divisors = []
    for d in range(1, int(math.isqrt(n)) + 1):
        if n % d == 0:
            divisors.append(d)
            if d != n // d:
                divisors.append(n // d)
    divisors.sort()
    for d in divisors:
        if pow(x, d, r) == 1:
            order = d
            break
    return order


def verify_BK_bound(r: int, B: int) -> bool:
    """Verify that |U_B| ≤ B(B+1)/2 for the given prime r and threshold B."""
    if r < 2:
        return False
    if B < 1:
        return True
    
    U_B_size = 0
    for x in range(1, r):
        ord_x = multiplicative_order(x, r)
        if ord_x <= B:
            U_B_size += 1
    
    bound = B * (B + 1) // 2
    return U_B_size <= bound


def main():
    """Run verification tests and print results."""
    test_cases = [
        (1009, 1),
        (1009, 2),
        (1009, 5),
        (1009, 10),
        (1009, 20),
        (1009, 30),
        (2003, 1),
        (2003, 5),
        (2003, 10),
        (2003, 20),
        (4001, 1),
        (4001, 5),
        (4001, 10),
        (4001, 20),
        (8009, 1),
        (8009, 5),
        (8009, 10),
        (16001, 1),
        (16001, 5),
        (16001, 10),
    ]
    
    all_pass = True
    for r, B in test_cases:
        result = verify_BK_bound(r, B)
        bound = B * (B + 1) // 2
        U_B_size = sum(1 for x in range(1, r) if multiplicative_order(x, r) <= B)
        status = "PASS" if result else "FAIL"
        if not result:
            all_pass = False
        print(f"  r={r}, B={B}: |U_B|={U_B_size}, bound={bound}, {status}")
    
    print(f"\nAll test cases pass: {all_pass}")
    print(json.dumps({"ok": all_pass}))


if __name__ == "__main__":
    main()
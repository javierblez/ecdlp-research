#!/usr/bin/env python3
"""
Verification script for ECDLP.R1122.H2: Bounded-Divisor & Safe-Prime Obstruction.

This script verifies:
1. Bounded-Divisor Obstruction: Given d ≤ c, d * W₁² ≥ r, and W ≥ W₁ + W₂,
   prove c * W² ≥ r.
2. Safe-Prime Obstruction: For r = 2q + 1 with q prime, the only proper
   non-trivial divisor of r-1 is d = 2. Given 2 * W₁² ≥ r and W ≥ W₁ + W₂,
   prove 2 * W² ≥ r.
"""

import sys
import random
import math


def is_prime(n: int) -> bool:
    """Check if n is prime (simple deterministic test for small numbers)."""
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    for i in range(3, int(math.sqrt(n)) + 1, 2):
        if n % i == 0:
            return False
    return True


def verify_bounded_divisor(r: int, d: int, c: int, W1: int, W2: int, W: int) -> tuple[bool, str]:
    """Check if the bounded-divisor inequality holds for given parameters."""
    # Check hypotheses
    if not (d <= c):
        return False, f"Hypothesis d ≤ c failed: {d} ≤ {c}"
    if not (d * W1 * W1 >= r):
        return False, f"Hypothesis d*W₁² ≥ r failed: {d}*{W1}² = {d * W1 * W1} ≥ {r}"
    if not (W >= W1 + W2):
        return False, f"Hypothesis W ≥ W₁ + W₂ failed: {W} ≥ {W1} + {W2} = {W1 + W2}"
    
    # Check conclusion
    if not (c * W * W >= r):
        return False, f"Conclusion c*W² ≥ r failed: {c}*{W}² = {c * W * W} ≥ {r}"
    
    return True, "OK"


def verify_safe_prime(r: int, q: int, W1: int, W2: int, W: int) -> tuple[bool, str]:
    """Check if the safe-prime inequality holds for given parameters."""
    # Check that r = 2q + 1 and q is prime
    if not (r == 2 * q + 1):
        return False, f"Safe prime condition failed: r = {r} ≠ 2*{q} + 1 = {2 * q + 1}"
    if not is_prime(q):
        return False, f"q = {q} is not prime"
    
    # Check hypotheses
    if not (2 * W1 * W1 >= r):
        return False, f"Hypothesis 2*W₁² ≥ r failed: 2*{W1}² = {2 * W1 * W1} ≥ {r}"
    if not (W >= W1 + W2):
        return False, f"Hypothesis W ≥ W₁ + W₂ failed: {W} ≥ {W1} + {W2} = {W1 + W2}"
    
    # Check conclusion
    if not (2 * W * W >= r):
        return False, f"Conclusion 2*W² ≥ r failed: 2*{W}² = {2 * W * W} ≥ {r}"
    
    return True, "OK"


def test_bounded_divisor_random(num_tests: int = 10000) -> bool:
    """Test random valid parameter combinations for bounded-divisor obstruction."""
    print(f"Running {num_tests} random tests for bounded-divisor obstruction...")
    for i in range(num_tests):
        # Generate random parameters satisfying hypotheses
        W1 = random.randint(1, 100)
        W2 = random.randint(0, 100)
        W = random.randint(W1 + W2, W1 + W2 + 100)
        d = random.randint(1, 20)
        c = random.randint(d, d + 20)  # c ≥ d
        # r must satisfy d * W1² ≥ r
        max_r = d * W1 * W1
        r = random.randint(1, max_r)
        
        ok, msg = verify_bounded_divisor(r, d, c, W1, W2, W)
        if not ok:
            print(f"Test {i} FAILED: {msg}")
            print(f"  r={r}, d={d}, c={c}, W1={W1}, W2={W2}, W={W}")
            return False
    
    print("All bounded-divisor random tests passed!")
    return True


def test_safe_prime_random(num_tests: int = 5000) -> bool:
    """Test random valid parameter combinations for safe-prime obstruction."""
    print(f"Running {num_tests} random tests for safe-prime obstruction...")
    
    # Small primes for q (since r = 2q + 1 must be reasonable)
    small_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
    
    for i in range(num_tests):
        q = random.choice(small_primes)
        r = 2 * q + 1
        W1 = random.randint(1, 100)
        W2 = random.randint(0, 100)
        W = random.randint(W1 + W2, W1 + W2 + 100)
        # Need 2 * W1² ≥ r
        if 2 * W1 * W1 < r:
            W1 = int(math.sqrt(r / 2)) + 1
            W = max(W, W1 + W2)
        
        ok, msg = verify_safe_prime(r, q, W1, W2, W)
        if not ok:
            print(f"Test {i} FAILED: {msg}")
            print(f"  r={r}, q={q}, W1={W1}, W2={W2}, W={W}")
            return False
    
    print("All safe-prime random tests passed!")
    return True


def test_edge_cases() -> bool:
    """Test edge cases."""
    print("Testing edge cases...")
    
    # Bounded-divisor edge cases
    # Case 1: Minimal values
    ok, msg = verify_bounded_divisor(1, 1, 1, 1, 0, 1)
    assert ok, f"Minimal case failed: {msg}"
    
    # Case 2: d = c (tight bound)
    ok, msg = verify_bounded_divisor(100, 5, 5, 5, 5, 10)
    assert ok, f"d=c case failed: {msg}"
    
    # Case 3: W2 = 0
    ok, msg = verify_bounded_divisor(50, 2, 10, 5, 0, 5)
    assert ok, f"W2=0 case failed: {msg}"
    
    # Case 4: W = W1 + W2 (tight bound)
    ok, msg = verify_bounded_divisor(196, 4, 8, 7, 3, 10)
    assert ok, f"W=W1+W2 case failed: {msg}"
    
    # Case 5: Large values
    ok, msg = verify_bounded_divisor(1000000, 100, 200, 100, 100, 200)
    assert ok, f"Large values case failed: {msg}"
    
    # Safe-prime edge cases
    # Case 1: Smallest safe prime (q=2, r=5)
    ok, msg = verify_safe_prime(5, 2, 2, 0, 2)
    assert ok, f"Smallest safe prime (q=2) failed: {msg}"
    
    # Case 2: q=3, r=7
    ok, msg = verify_safe_prime(7, 3, 2, 1, 3)
    assert ok, f"Safe prime q=3 failed: {msg}"
    
    # Case 3: Tight bounds
    ok, msg = verify_safe_prime(23, 11, 4, 0, 4)  # 2*4²=32 ≥ 23
    assert ok, f"Tight bounds case failed: {msg}"
    
    # Case 4: W2 > 0
    ok, msg = verify_safe_prime(47, 23, 5, 3, 8)  # 2*5²=50 ≥ 47
    assert ok, f"W2>0 case failed: {msg}"
    
    print("All edge cases passed!")
    return True


def test_amgm_inequality() -> bool:
    """Directly verify the AM-GM inequality (a+b)² ≥ 4ab."""
    print("Testing AM-GM inequality...")
    for a in range(0, 50):
        for b in range(0, 50):
            lhs = (a + b) ** 2
            rhs = 4 * a * b
            if lhs < rhs:
                print(f"AM-GM failed for a={a}, b={b}: {lhs} < {rhs}")
                return False
    print("AM-GM inequality holds for all tested values!")
    return True


def main():
    print("=" * 60)
    print("ECDLP.R1122.H2 Verification")
    print("Bounded-Divisor & Safe-Prime Obstruction")
    print("=" * 60)
    
    # Test AM-GM directly
    if not test_amgm_inequality():
        return 1
    
    # Test edge cases
    if not test_edge_cases():
        return 1
    
    # Test random cases for bounded-divisor
    if not test_bounded_divisor_random(10000):
        return 1
    
    # Test random cases for safe-prime
    if not test_safe_prime_random(5000):
        return 1
    
    print("=" * 60)
    print("ALL TESTS PASSED!")
    print("The inequalities c*W² ≥ r (bounded-divisor) and 2*W² ≥ r (safe-prime)")
    print("hold under the given hypotheses.")
    print("=" * 60)
    # Print JSON result for verification
    print('{"ok": true}')
    return 0


if __name__ == "__main__":
    sys.exit(main())
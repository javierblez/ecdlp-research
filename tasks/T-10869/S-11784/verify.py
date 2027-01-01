#!/usr/bin/env python3
"""
Verification script for ECDLP.R1121.H1: Short-Interval Tame-Wild Pollard Kangaroo Work Conservation.

This script verifies the inequality 4*N ≤ W^2 under the hypotheses:
- N ≤ m*T (tame span covers interval)
- m ≤ V (wild steps meet tame trail)
- T + V ≤ W (total work bound)

The proof uses AM-GM: (T+V)² ≥ 4TV ≥ 4mT ≥ 4N, and W ≥ T+V implies W² ≥ (T+V)².
"""

import sys
import random

def verify_inequality(N: int, m: int, T: int, V: int, W: int) -> bool:
    """Check if the inequality holds for given parameters."""
    # Check hypotheses
    if not (N <= m * T):
        return False, f"Hypothesis N ≤ m*T failed: {N} ≤ {m}*{T} = {m*T}"
    if not (m <= V):
        return False, f"Hypothesis m ≤ V failed: {m} ≤ {V}"
    if not (T + V <= W):
        return False, f"Hypothesis T+V ≤ W failed: {T}+{V} = {T+V} ≤ {W}"
    
    # Check conclusion
    if not (4 * N <= W * W):
        return False, f"Conclusion 4*N ≤ W² failed: 4*{N} = {4*N} ≤ {W}² = {W*W}"
    
    return True, "OK"

def test_random_cases(num_tests: int = 10000) -> bool:
    """Test random valid parameter combinations."""
    print(f"Running {num_tests} random tests...")
    for i in range(num_tests):
        # Generate random parameters satisfying hypotheses
        m = random.randint(1, 100)
        T = random.randint(1, 100)
        V = random.randint(m, 100)  # V ≥ m
        N = random.randint(1, m * T)  # N ≤ m*T
        W = random.randint(T + V, T + V + 100)  # W ≥ T+V
        
        ok, msg = verify_inequality(N, m, T, V, W)
        if not ok:
            print(f"Test {i} FAILED: {msg}")
            print(f"  N={N}, m={m}, T={T}, V={V}, W={W}")
            return False
    
    print("All random tests passed!")
    return True

def test_edge_cases() -> bool:
    """Test edge cases."""
    print("Testing edge cases...")
    
    # Case 1: Minimal values
    ok, msg = verify_inequality(1, 1, 1, 1, 2)
    assert ok, f"Minimal case failed: {msg}"
    
    # Case 2: N = m*T (tight bound)
    ok, msg = verify_inequality(100, 10, 10, 10, 20)
    assert ok, f"N=m*T case failed: {msg}"
    
    # Case 3: m = V (tight bound)
    ok, msg = verify_inequality(50, 5, 10, 5, 15)
    assert ok, f"m=V case failed: {msg}"
    
    # Case 4: T+V = W (tight bound)
    ok, msg = verify_inequality(30, 3, 10, 5, 15)
    assert ok, f"T+V=W case failed: {msg}"
    
    # Case 5: Large values
    ok, msg = verify_inequality(1000000, 1000, 1000, 1000, 2000)
    assert ok, f"Large values case failed: {msg}"
    
    # Case 6: N=1, large m,T
    ok, msg = verify_inequality(1, 1000, 1000, 1000, 2000)
    assert ok, f"N=1 case failed: {msg}"
    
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
    print("ECDLP.R1121.H1 Verification")
    print("Short-Interval Tame-Wild Pollard Kangaroo Work Conservation")
    print("=" * 60)
    
    # Test AM-GM directly
    if not test_amgm_inequality():
        return 1
    
    # Test edge cases
    if not test_edge_cases():
        return 1
    
    # Test random cases
    if not test_random_cases(10000):
        return 1
    
    print("=" * 60)
    print("ALL TESTS PASSED!")
    print("The inequality 4*N ≤ W² holds under the given hypotheses.")
    print("=" * 60)
    # Print JSON result for verification
    print('{"ok": true}')
    return 0

if __name__ == "__main__":
    sys.exit(main())
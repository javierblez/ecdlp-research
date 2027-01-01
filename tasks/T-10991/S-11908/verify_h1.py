#!/usr/bin/env python3
"""
Verification script for ECDLP.R1128.H1
Tests the arithmetic inequalities for Floyd/Brent cycle-detection work conservation.
"""

import random

def verify_inequalities(tail, cyc, W_Floyd, W_Brent, r):
    """
    Verify the three main inequalities from H1:
    1. 9 * r <= W_Floyd^2
    2. r <= W_Floyd^2
    3. r <= W_Brent^2
    
    Given the assumptions:
    - r <= (tail + cyc)^2
    - 3 * (tail + cyc) <= W_Floyd
    - tail + cyc <= W_Brent
    """
    sum_tail_cyc = tail + cyc
    
    # Check assumptions
    if r > sum_tail_cyc ** 2:
        return False, f"Birthday floor violated: r={r} > (tail+cyc)^2={sum_tail_cyc**2}"
    if 3 * sum_tail_cyc > W_Floyd:
        return False, f"Floyd bound violated: 3*(tail+cyc)={3*sum_tail_cyc} > W_Floyd={W_Floyd}"
    if sum_tail_cyc > W_Brent:
        return False, f"Brent bound violated: tail+cyc={sum_tail_cyc} > W_Brent={W_Brent}"
    
    # Check conclusions
    if 9 * r > W_Floyd ** 2:
        return False, f"9*r <= W_Floyd^2 violated: 9*r={9*r} > W_Floyd^2={W_Floyd**2}"
    if r > W_Floyd ** 2:
        return False, f"r <= W_Floyd^2 violated: r={r} > W_Floyd^2={W_Floyd**2}"
    if r > W_Brent ** 2:
        return False, f"r <= W_Brent^2 violated: r={r} > W_Brent^2={W_Brent**2}"
    
    return True, "OK"

def run_random_tests(num_tests=10000):
    """Run random tests with valid parameter ranges."""
    random.seed(42)
    passed = 0
    failed = 0
    
    for _ in range(num_tests):
        # Generate random parameters
        tail = random.randint(0, 1000)
        cyc = random.randint(1, 1000)  # cyc >= 1 for a cycle
        sum_tc = tail + cyc
        
        # r must satisfy r <= (tail + cyc)^2
        r = random.randint(1, sum_tc ** 2)
        
        # W_Floyd must satisfy 3 * (tail + cyc) <= W_Floyd
        W_Floyd = random.randint(3 * sum_tc, 3 * sum_tc + 1000)
        
        # W_Brent must satisfy tail + cyc <= W_Brent
        W_Brent = random.randint(sum_tc, sum_tc + 1000)
        
        ok, msg = verify_inequalities(tail, cyc, W_Floyd, W_Brent, r)
        if ok:
            passed += 1
        else:
            failed += 1
            print(f"FAIL: tail={tail}, cyc={cyc}, r={r}, W_Floyd={W_Floyd}, W_Brent={W_Brent}: {msg}")
    
    print(f"Random tests: {passed} passed, {failed} failed")
    return failed == 0

def run_edge_cases():
    """Run specific edge case tests."""
    test_cases = [
        # Minimal values
        (0, 1, 1, 3, 1),
        # Exact bounds
        (0, 5, 25, 15, 5),
        (2, 3, 25, 15, 5),
        (10, 10, 400, 60, 20),
        # Large values
        (100, 200, 90000, 900, 300),
        # W_Floyd exactly at bound
        (5, 5, 100, 30, 10),
        # W_Brent exactly at bound (W_Floyd must be >= 3*10=30)
        (5, 5, 100, 30, 10),
        # r exactly at birthday bound
        (3, 7, 100, 30, 100),
    ]
    
    passed = 0
    failed = 0
    for tail, cyc, r, W_Floyd, W_Brent in test_cases:
        ok, msg = verify_inequalities(tail, cyc, W_Floyd, W_Brent, r)
        if ok:
            passed += 1
            print(f"PASS: tail={tail}, cyc={cyc}, r={r}, W_Floyd={W_Floyd}, W_Brent={W_Brent}")
        else:
            failed += 1
            print(f"FAIL: tail={tail}, cyc={cyc}, r={r}, W_Floyd={W_Floyd}, W_Brent={W_Brent}: {msg}")
    
    print(f"Edge cases: {passed} passed, {failed} failed")
    return failed == 0

def run_exhaustive_small():
    """Exhaustive check for small values."""
    max_val = 20
    passed = 0
    failed = 0
    
    for tail in range(max_val + 1):
        for cyc in range(1, max_val + 1):
            sum_tc = tail + cyc
            for r in range(1, sum_tc ** 2 + 1):
                for W_Floyd in range(3 * sum_tc, 3 * sum_tc + 5):
                    for W_Brent in range(sum_tc, sum_tc + 5):
                        ok, msg = verify_inequalities(tail, cyc, W_Floyd, W_Brent, r)
                        if ok:
                            passed += 1
                        else:
                            failed += 1
                            print(f"FAIL: tail={tail}, cyc={cyc}, r={r}, W_Floyd={W_Floyd}, W_Brent={W_Brent}: {msg}")
    
    print(f"Exhaustive small: {passed} passed, {failed} failed")
    return failed == 0

if __name__ == "__main__":
    print("=" * 60)
    print("ECDLP.R1128.H1 Verification")
    print("=" * 60)
    
    all_ok = True
    
    print("\n1. Running edge cases...")
    all_ok &= run_edge_cases()
    
    print("\n2. Running exhaustive small values...")
    all_ok &= run_exhaustive_small()
    
    print("\n3. Running random tests...")
    all_ok &= run_random_tests(5000)
    
    if all_ok:
        print('{"ok": true}')
    else:
        print('{"ok": false}')
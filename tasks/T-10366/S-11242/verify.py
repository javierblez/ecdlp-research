#!/usr/bin/env python3
"""Verification script for ECDLP.R1101.H2: (d*T2)^2 >= d*r and (d*T2)^2 >= r given d>=1 and d*T2^2>=r"""

def verify_theorem():
    """Test the theorem with various concrete values"""
    test_cases = [
        # (r, d, T2)
        (10, 1, 4),      # d=1, T2=4, d*T2^2=16 >= 10
        (10, 2, 3),      # d=2, T2=3, d*T2^2=18 >= 10
        (100, 3, 6),     # d=3, T2=6, d*T2^2=108 >= 100
        (50, 5, 4),      # d=5, T2=4, d*T2^2=80 >= 50
        (1000, 10, 10),  # d=10, T2=10, d*T2^2=1000 >= 1000
        (1, 1, 1),       # minimal case
        (100, 1, 10),    # d=1, T2=10
        (999, 7, 12),    # d=7, T2=12, d*T2^2=1008 >= 999
    ]
    
    all_passed = True
    for r, d, T2 in test_cases:
        # Check hypothesis
        if d < 1:
            print(f"FAIL: d={d} < 1 for r={r}, d={d}, T2={T2}")
            all_passed = False
            continue
        if d * T2 * T2 < r:
            print(f"FAIL: hypothesis d*T2^2 >= r violated for r={r}, d={d}, T2={T2}: {d}*{T2}^2={d*T2*T2} < {r}")
            all_passed = False
            continue
        
        # Check conclusions
        W = d * T2
        W2 = W * W
        
        if W2 < d * r:
            print(f"FAIL: (d*T2)^2 >= d*r violated for r={r}, d={d}, T2={T2}: {W}^2={W2} < {d}*{r}={d*r}")
            all_passed = False
            continue
            
        if W2 < r:
            print(f"FAIL: (d*T2)^2 >= r violated for r={r}, d={d}, T2={T2}: {W}^2={W2} < {r}")
            all_passed = False
            continue
            
        print(f"PASS: r={r}, d={d}, T2={T2} -> W={W}, W^2={W2}, d*r={d*r}, r={r}")
    
    # Test edge cases with random values
    import random
    random.seed(42)
    for _ in range(1000):
        r = random.randint(1, 10000)
        d = random.randint(1, 100)
        # Choose T2 such that d*T2^2 >= r
        min_T2 = int((r / d) ** 0.5)
        if min_T2 * min_T2 * d < r:
            min_T2 += 1
        T2 = random.randint(min_T2, min_T2 + 10)
        
        W = d * T2
        W2 = W * W
        
        if W2 < d * r or W2 < r:
            print(f"FAIL random: r={r}, d={d}, T2={T2} -> W^2={W2}, d*r={d*r}, r={r}")
            all_passed = False
            break
    else:
        print("All 1000 random tests passed!")
    
    return all_passed

if __name__ == "__main__":
    success = verify_theorem()
    if success:
        print("\nAll tests passed!")
        print('{"ok": true}')
    else:
        print("\nSome tests failed!")
        print('{"ok": false}')
        exit(1)
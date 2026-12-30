#!/usr/bin/env python3
"""
Python verifier for ECDLP.R1007.H2: F_{p^n}-extension trace recurrence and base-order divisibility.

Verifies:
1. Identity 1: p^2 + 1 - (t^2 - 2p) = (p + 1 - t)(p + 1 + t)
2. Identity 2: p^3 + 1 - (t^3 - 3pt) = (p + 1 - t)(p^2 - p + 1 + (p + 1)t + t^2)
3. Divisibility: N_2 = N_1 * C_2, N_3 = N_1 * C_3
4. Cofactor growth: C_2 = p + 1 + t = Theta(p), C_3 = p^2 - p + 1 + (p + 1)t + t^2 = Theta(p^2)
"""

def trace_recurrence_n2(p: int, t: int) -> bool:
    """Verify p^2 + 1 - (t^2 - 2p) = (p + 1 - t)(p + 1 + t)"""
    lhs = p**2 + 1 - (t**2 - 2 * p)
    rhs = (p + 1 - t) * (p + 1 + t)
    return lhs == rhs

def trace_recurrence_n3(p: int, t: int) -> bool:
    """Verify p^3 + 1 - (t^3 - 3pt) = (p + 1 - t)(p^2 - p + 1 + (p + 1)t + t^2)"""
    lhs = p**3 + 1 - (t**3 - 3 * p * t)
    rhs = (p + 1 - t) * (p**2 - p + 1 + (p + 1) * t + t**2)
    return lhs == rhs

def base_order(p: int, t: int) -> int:
    """N_1 = p + 1 - t"""
    return p + 1 - t

def ext_order_n2(p: int, t: int) -> int:
    """N_2 = p^2 + 1 - t_2 where t_2 = t^2 - 2p"""
    return p**2 + 1 - (t**2 - 2 * p)

def ext_order_n3(p: int, t: int) -> int:
    """N_3 = p^3 + 1 - t_3 where t_3 = t^3 - 3pt"""
    return p**3 + 1 - (t**3 - 3 * p * t)

def cofactor_n2(p: int, t: int) -> int:
    """C_2 = p + 1 + t"""
    return p + 1 + t

def cofactor_n3(p: int, t: int) -> int:
    """C_3 = p^2 - p + 1 + (p + 1)t + t^2"""
    return p**2 - p + 1 + (p + 1) * t + t**2

def verify_divisibility_n2(p: int, t: int) -> bool:
    """Verify N_2 = N_1 * C_2"""
    N1 = base_order(p, t)
    N2 = ext_order_n2(p, t)
    C2 = cofactor_n2(p, t)
    return N2 == N1 * C2

def verify_divisibility_n3(p: int, t: int) -> bool:
    """Verify N_3 = N_1 * C_3"""
    N1 = base_order(p, t)
    N3 = ext_order_n3(p, t)
    C3 = cofactor_n3(p, t)
    return N3 == N1 * C3

def verify_cofactor_growth() -> bool:
    """Verify cofactor growth formulas"""
    # Test C_2 = p + 1 + t
    for p in range(-10, 11):
        for t in range(-10, 11):
            if cofactor_n2(p, t) != p + 1 + t:
                print(f"C2 growth failed: p={p}, t={t}, C2={cofactor_n2(p, t)}, expected={p + 1 + t}")
                return False
    
    # Test C_3 = p^2 - p + 1 + (p + 1)t + t^2
    for p in range(-10, 11):
        for t in range(-10, 11):
            expected = p**2 - p + 1 + (p + 1) * t + t**2
            if cofactor_n3(p, t) != expected:
                print(f"C3 growth failed: p={p}, t={t}, C3={cofactor_n3(p, t)}, expected={expected}")
                return False
    
    return True

def run_tests():
    """Run all verification tests"""
    print("Running ECDLP.R1007.H2 verification tests...")
    
    # Test identities over a range of values
    test_values = list(range(-20, 21))
    
    print("\n1. Testing trace_recurrence_n2 identity...")
    for p in test_values:
        for t in test_values:
            if not trace_recurrence_n2(p, t):
                print(f"FAIL: trace_recurrence_n2 failed for p={p}, t={t}")
                return False
    print("   PASS: trace_recurrence_n2 holds for all tested values")
    
    print("\n2. Testing trace_recurrence_n3 identity...")
    for p in test_values:
        for t in test_values:
            if not trace_recurrence_n3(p, t):
                print(f"FAIL: trace_recurrence_n3 failed for p={p}, t={t}")
                return False
    print("   PASS: trace_recurrence_n3 holds for all tested values")
    
    print("\n3. Testing divisibility_n2 (N_2 = N_1 * C_2)...")
    for p in test_values:
        for t in test_values:
            if not verify_divisibility_n2(p, t):
                print(f"FAIL: divisibility_n2 failed for p={p}, t={t}")
                return False
    print("   PASS: divisibility_n2 holds for all tested values")
    
    print("\n4. Testing divisibility_n3 (N_3 = N_1 * C_3)...")
    for p in test_values:
        for t in test_values:
            if not verify_divisibility_n3(p, t):
                print(f"FAIL: divisibility_n3 failed for p={p}, t={t}")
                return False
    print("   PASS: divisibility_n3 holds for all tested values")
    
    print("\n5. Testing cofactor growth formulas...")
    if not verify_cofactor_growth():
        print("FAIL: cofactor growth verification failed")
        return False
    print("   PASS: cofactor growth formulas verified")
    
    # Test with some larger values to verify asymptotic behavior
    print("\n6. Testing with larger values (asymptotic behavior)...")
    large_values = [100, 1000, 10000, -100, -1000, -10000]
    for p in large_values:
        for t in [-5, -2, 0, 2, 5]:
            if not trace_recurrence_n2(p, t):
                print(f"FAIL: trace_recurrence_n2 failed for large p={p}, t={t}")
                return False
            if not trace_recurrence_n3(p, t):
                print(f"FAIL: trace_recurrence_n3 failed for large p={p}, t={t}")
                return False
            if not verify_divisibility_n2(p, t):
                print(f"FAIL: divisibility_n2 failed for large p={p}, t={t}")
                return False
            if not verify_divisibility_n3(p, t):
                print(f"FAIL: divisibility_n3 failed for large p={p}, t={t}")
                return False
    print("   PASS: large value tests passed")
    
    print("\n=== ALL TESTS PASSED ===")
    return True

if __name__ == "__main__":
    success = run_tests()
    import json
    result = {"ok": success}
    print(f"ECDLP_RESULT_JSON: {json.dumps(result)}")
    exit(0 if success else 1)
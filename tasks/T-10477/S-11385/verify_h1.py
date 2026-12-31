#!/usr/bin/env python3
"""
Deterministic verification of ECDLP.R1104.H1 mathematical inequalities.

Verifies:
1. Largest-Prime-Factor Floor: W_PH ≥ w_q and w_q² ≥ q ⟹ W_PH² ≥ q
2. Prime-Power Stage Floor: W_pp ≥ e·w_q and w_q² ≥ q ⟹ W_pp² ≥ e²·q
"""

import json
import sys


def verify_largest_prime_factor_floor():
    """Verify W_PH ≥ w_q and w_q² ≥ q ⟹ W_PH² ≥ q"""
    violations = []
    test_cases = 0
    
    # Test a range of values
    for q in range(2, 50):
        for m in range(1, 10):
            for wq in range(1, 50):
                if wq * wq < q:
                    continue
                for W_PH in range(wq, 60):
                    test_cases += 1
                    if W_PH * W_PH < q:
                        violations.append({
                            "q": q, "m": m, "wq": wq, "W_PH": W_PH,
                            "wq_sq": wq * wq, "W_PH_sq": W_PH * W_PH
                        })
    return test_cases, violations


def verify_prime_power_floor():
    """Verify W_pp ≥ e·w_q and w_q² ≥ q ⟹ W_pp² ≥ e²·q"""
    violations = []
    test_cases = 0
    
    # Test a range of values
    for q in range(1, 30):
        for e in range(1, 10):
            for wq in range(1, 30):
                if wq * wq < q:
                    continue
                for W_pp in range(e * wq, 80):
                    test_cases += 1
                    if W_pp * W_pp < e * e * q:
                        violations.append({
                            "q": q, "e": e, "wq": wq, "W_pp": W_pp,
                            "wq_sq": wq * wq, "W_pp_sq": W_pp * W_pp,
                            "e_sq_q": e * e * q
                        })
    return test_cases, violations


def main():
    print("Verifying ECDLP.R1104.H1 mathematical inequalities...")
    print("=" * 60)
    
    # Test 1: Largest-Prime-Factor Floor
    print("\n1. Largest-Prime-Factor Floor (W_PH² ≥ q)")
    print("-" * 60)
    tc1, v1 = verify_largest_prime_factor_floor()
    print(f"   Test cases: {tc1}")
    print(f"   Violations: {len(v1)}")
    if v1:
        print(f"   FIRST VIOLATION: {v1[0]}")
    
    # Test 2: Prime-Power Stage Floor
    print("\n2. Prime-Power Stage Floor (W_pp² ≥ e²·q)")
    print("-" * 60)
    tc2, v2 = verify_prime_power_floor()
    print(f"   Test cases: {tc2}")
    print(f"   Violations: {len(v2)}")
    if v2:
        print(f"   FIRST VIOLATION: {v2[0]}")
    
    # Summary
    total_tests = tc1 + tc2
    total_violations = len(v1) + len(v2)
    
    print("\n" + "=" * 60)
    print(f"SUMMARY: {total_tests} total test cases, {total_violations} violations")
    
    if total_violations == 0:
        print("✓ ALL MATHEMATICAL INEQUALITIES VERIFIED")
        result = {"ok": True, "math_verified": True, "total_tests": total_tests, "violations": 0}
    else:
        print("✗ VIOLATIONS FOUND")
        result = {"ok": False, "math_verified": False, "total_tests": total_tests, "violations": total_violations, "details": v1 + v2}
    
    # Output JSON result
    print(f"\nECDLP_RESULT_JSON: {json.dumps(result)}")
    
    return 0 if total_violations == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
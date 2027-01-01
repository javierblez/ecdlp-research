#!/usr/bin/env python3
"""
Deterministic arithmetic verification for ECDLP.R1124.H2
Tests cofactor-split conservation (W_h^2 + r <= W_full^2, r <= W_full^2)
and unfactored full-group conservation (r <= W_gen^2).
"""
import json
import sys

def verify_cofactor_split():
    """Verify W_h^2 + r <= W_full^2 and r <= W_full^2 given W_h + W_r <= W_full and r <= W_r^2"""
    violations = 0
    total = 0
    
    # Test a range of values
    for W_h in range(0, 50):
        for W_r in range(0, 50):
            for W_full in range(W_h + W_r, 60):  # W_h + W_r <= W_full
                for r in range(0, W_r * W_r + 1):  # r <= W_r^2
                    total += 1
                    lhs1 = W_h * W_h + r
                    rhs1 = W_full * W_full
                    if lhs1 > rhs1:
                        violations += 1
                        print(f"VIOLATION cofactor-split 1: W_h={W_h}, W_r={W_r}, W_full={W_full}, r={r}: {lhs1} > {rhs1}")
                    if r > rhs1:
                        violations += 1
                        print(f"VIOLATION cofactor-split 2: W_h={W_h}, W_r={W_r}, W_full={W_full}, r={r}: {r} > {rhs1}")
    return violations, total

def verify_unfactored():
    """Verify r <= W_gen^2 given h >= 1 and h*r <= W_gen^2"""
    violations = 0
    total = 0
    
    for h in range(1, 20):
        for r in range(0, 200):
            for W_gen in range(0, 30):
                if h * r <= W_gen * W_gen:
                    total += 1
                    if r > W_gen * W_gen:
                        violations += 1
                        print(f"VIOLATION unfactored: h={h}, r={r}, W_gen={W_gen}: {r} > {W_gen * W_gen}")
    return violations, total

def verify_edge_cases():
    """Test specific edge cases and larger ranges"""
    violations = 0
    total = 0
    
    # Edge case: h=1 (prime order)
    for r in range(0, 1000):
        for W_gen in range(0, 50):
            if 1 * r <= W_gen * W_gen:
                total += 1
                if r > W_gen * W_gen:
                    violations += 1
                    print(f"VIOLATION h=1: r={r}, W_gen={W_gen}")
    
    # Edge case: W_h = 0
    for W_r in range(0, 100):
        for W_full in range(W_r, 120):
            for r in range(0, W_r * W_r + 1):
                total += 1
                if 0 * 0 + r > W_full * W_full:
                    violations += 1
                    print(f"VIOLATION W_h=0: W_r={W_r}, W_full={W_full}, r={r}")
                if r > W_full * W_full:
                    violations += 1
                    print(f"VIOLATION W_h=0 (r): W_r={W_r}, W_full={W_full}, r={r}")
    
    # Edge case: W_r = 0 (so r=0)
    for W_h in range(0, 100):
        for W_full in range(W_h, 120):
            total += 1
            if W_h * W_h + 0 > W_full * W_full:
                violations += 1
                print(f"VIOLATION W_r=0: W_h={W_h}, W_full={W_full}")
            if 0 > W_full * W_full:
                violations += 1
    
    # Larger random-like values
    import random
    random.seed(42)
    for _ in range(10000):
        W_h = random.randint(0, 200)
        W_r = random.randint(0, 200)
        W_full = random.randint(W_h + W_r, W_h + W_r + 100)
        r = random.randint(0, W_r * W_r)
        total += 1
        if W_h * W_h + r > W_full * W_full:
            violations += 1
            print(f"VIOLATION random: W_h={W_h}, W_r={W_r}, W_full={W_full}, r={r}")
        if r > W_full * W_full:
            violations += 1
            print(f"VIOLATION random (r): W_h={W_h}, W_r={W_r}, W_full={W_full}, r={r}")
        
        h = random.randint(1, 50)
        W_gen = random.randint(0, 200)
        if h * r <= W_gen * W_gen:
            total += 1
            if r > W_gen * W_gen:
                violations += 1
                print(f"VIOLATION unfactored random: h={h}, r={r}, W_gen={W_gen}")
    
    return violations, total

def main():
    print("Starting arithmetic verification for ECDLP.R1124.H2...")
    
    print("\n1. Testing cofactor-split conservation...")
    v1, t1 = verify_cofactor_split()
    print(f"   Cofactor-split: {v1} violations out of {t1} cases")
    
    print("\n2. Testing unfactored full-group conservation...")
    v2, t2 = verify_unfactored()
    print(f"   Unfactored: {v2} violations out of {t2} cases")
    
    print("\n3. Testing edge cases and larger ranges...")
    v3, t3 = verify_edge_cases()
    print(f"   Edge cases: {v3} violations out of {t3} cases")
    
    total_violations = v1 + v2 + v3
    total_cases = t1 + t2 + t3
    
    print(f"\n{'='*50}")
    print(f"Total: {total_violations} violations out of {total_cases} cases")
    print(f"{'='*50}")
    
    if total_violations == 0:
        print("SUCCESS: All arithmetic checks passed!")
        result = {"ok": True, "total_cases": total_cases, "violations": 0}
    else:
        print("FAILURE: Some arithmetic checks failed!")
        result = {"ok": False, "total_cases": total_cases, "violations": total_violations}
    
    # Print JSON result for verification
    print(f"\nECDLP_RESULT_JSON: {json.dumps(result)}")
    
    return 0 if total_violations == 0 else 1

if __name__ == "__main__":
    sys.exit(main())
#!/usr/bin/env python3
"""
Deterministic verification of ECDLP.R1124.H2 arithmetic inequalities.
Tests cofactor-split conservation (W_h^2 + r <= W_full^2, r <= W_full^2)
and unfactored full-group conservation (h*r <= W_gen^2 => r <= W_gen^2).
"""

def verify_cofactor_split():
    """Verify W_h^2 + r <= W_full^2 and r <= W_full^2 given r <= W_r^2 and W_h + W_r <= W_full."""
    violations = 0
    total = 0
    
    # Test small values exhaustively
    for h in range(1, 6):
        for W_h in range(0, 11):
            for W_r in range(0, 11):
                for W_full in range(0, 21):
                    for r in range(0, 21):
                        if r <= W_r * W_r and W_h + W_r <= W_full:
                            total += 1
                            lhs1 = W_h * W_h + r
                            rhs1 = W_full * W_full
                            lhs2 = r
                            rhs2 = W_full * W_full
                            
                            if lhs1 > rhs1:
                                print(f"VIOLATION cofactor-split 1: h={h}, W_h={W_h}, W_r={W_r}, W_full={W_full}, r={r}: {lhs1} > {rhs1}")
                                violations += 1
                            if lhs2 > rhs2:
                                print(f"VIOLATION cofactor-split 2: h={h}, W_h={W_h}, W_r={W_r}, W_full={W_full}, r={r}: {lhs2} > {rhs2}")
                                violations += 1
    
    print(f"Cofactor-split: {total} cases tested, {violations} violations")
    return violations == 0

def verify_unfactored():
    """Verify h*r <= W_gen^2 => r <= W_gen^2 given h >= 1."""
    violations = 0
    total = 0
    
    for h in range(1, 6):
        for r in range(0, 21):
            for W_gen in range(0, 21):
                if h * r <= W_gen * W_gen:
                    total += 1
                    if r > W_gen * W_gen:
                        print(f"VIOLATION unfactored: h={h}, r={r}, W_gen={W_gen}: {r} > {W_gen * W_gen}")
                        violations += 1
    
    print(f"Unfactored: {total} cases tested, {violations} violations")
    return violations == 0

def verify_realistic_scenarios():
    """Test with realistic cryptographic parameters."""
    violations = 0
    total = 0
    
    # Realistic curve parameters: small primes for testing
    test_cases = [
        # (h, r, W_h, W_r, W_full, W_gen) - typical BSGS/pollard rho work estimates
        (1, 101, 0, 11, 11, 11),      # prime order, no cofactor
        (2, 101, 1, 11, 12, 15),      # cofactor 2
        (4, 101, 2, 11, 13, 21),      # cofactor 4
        (1, 1009, 0, 32, 32, 32),     # larger prime
        (2, 1009, 1, 32, 33, 45),     # cofactor 2
        (4, 1009, 2, 32, 34, 64),     # cofactor 4
        (8, 1009, 3, 32, 35, 90),     # cofactor 8
        (1, 10007, 0, 101, 101, 101),
        (2, 10007, 1, 101, 102, 143),
        (4, 10007, 2, 101, 103, 201),
    ]
    
    for h, r, W_h, W_r, W_full, W_gen in test_cases:
        total += 1
        # Cofactor-split conditions
        cond1 = r <= W_r * W_r
        cond2 = W_h + W_r <= W_full
        
        if cond1 and cond2:
            if W_h * W_h + r > W_full * W_full:
                print(f"VIOLATION realistic cofactor-split 1: h={h}, r={r}, W_h={W_h}, W_r={W_r}, W_full={W_full}")
                violations += 1
            if r > W_full * W_full:
                print(f"VIOLATION realistic cofactor-split 2: h={h}, r={r}, W_full={W_full}")
                violations += 1
        
        # Unfactored condition
        if h * r <= W_gen * W_gen:
            if r > W_gen * W_gen:
                print(f"VIOLATION realistic unfactored: h={h}, r={r}, W_gen={W_gen}")
                violations += 1
    
    print(f"Realistic scenarios: {total} cases tested, {violations} violations")
    return violations == 0

def main():
    print("=" * 60)
    print("ECDLP.R1124.H2 Arithmetic Verification")
    print("=" * 60)
    
    ok1 = verify_cofactor_split()
    ok2 = verify_unfactored()
    ok3 = verify_realistic_scenarios()
    
    print("=" * 60)
    if ok1 and ok2 and ok3:
        print("ALL TESTS PASSED")
        import json
        print(json.dumps({"ok": True}))
        return 0
    else:
        print("SOME TESTS FAILED")
        import json
        print(json.dumps({"ok": False}))
        return 1

if __name__ == "__main__":
    exit(main())

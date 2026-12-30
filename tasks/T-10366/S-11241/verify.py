#!/usr/bin/env python3
"""
Verification script for ECDLP.R1101.H2: Oracle-Free Coset-Enumeration Work Conservation

For any r, d, T2 in N with d >= 1 and d * T2^2 >= r, prove (d * T2)^2 >= d * r and (d * T2)^2 >= r.

This script exhaustively checks the statement on a grid of small integer values.
"""

def verify_h2(max_val: int = 50) -> bool:
    """Verify the H2 statement for all r, d, T2 in [0, max_val]."""
    violations = []
    
    for r in range(max_val + 1):
        for d in range(1, max_val + 1):  # d >= 1
            for T2 in range(max_val + 1):
                # Check hypothesis: d * T2 * T2 >= r
                if d * T2 * T2 >= r:
                    # Check conclusions
                    lhs = (d * T2) * (d * T2)
                    rhs1 = d * r
                    rhs2 = r
                    
                    if not (lhs >= rhs1 and lhs >= rhs2):
                        violations.append((r, d, T2, lhs, rhs1, rhs2))
    
    if violations:
        print(f"FAIL: Found {len(violations)} violations:")
        for v in violations[:10]:
            print(f"  r={v[0]}, d={v[1]}, T2={v[2]}, (d*T2)^2={v[3]}, d*r={v[4]}, r={v[5]}")
        return False
    else:
        print(f"PASS: Verified for all r, d, T2 in [0, {max_val}] with d >= 1")
        return True


def verify_algebraic_identity(max_val: int = 50) -> bool:
    """Verify the key algebraic identity: (d * T2)^2 = d * (d * T2^2)."""
    violations = []
    
    for d in range(max_val + 1):
        for T2 in range(max_val + 1):
            lhs = (d * T2) * (d * T2)
            rhs = d * (d * T2 * T2)
            if lhs != rhs:
                violations.append((d, T2, lhs, rhs))
    
    if violations:
        print(f"FAIL: Algebraic identity violated for {len(violations)} cases")
        for v in violations[:10]:
            print(f"  d={v[0]}, T2={v[1]}, lhs={v[2]}, rhs={v[3]}")
        return False
    else:
        print(f"PASS: Algebraic identity (d*T2)^2 = d*(d*T2^2) holds for all d, T2 in [0, {max_val}]")
        return True


def verify_monotonicity(max_val: int = 50) -> bool:
    """Verify that if a >= b then d*a >= d*b for d >= 0."""
    violations = []
    
    for d in range(max_val + 1):
        for a in range(max_val + 1):
            for b in range(max_val + 1):
                if a >= b:
                    if not (d * a >= d * b):
                        violations.append((d, a, b, d*a, d*b))
    
    if violations:
        print(f"FAIL: Monotonicity violated for {len(violations)} cases")
        for v in violations[:10]:
            print(f"  d={v[0]}, a={v[1]}, b={v[2]}, d*a={v[3]}, d*b={v[4]}")
        return False
    else:
        print(f"PASS: Monotonicity holds for all d, a, b in [0, {max_val}]")
        return True


def main():
    print("=" * 60)
    print("ECDLP.R1101.H2 Verification")
    print("=" * 60)
    
    ok = True
    ok &= verify_algebraic_identity(100)
    ok &= verify_monotonicity(100)
    ok &= verify_h2(100)
    
    print("=" * 60)
    if ok:
        print("ALL CHECKS PASSED")
        print('{"ok": true}')
    else:
        print("SOME CHECKS FAILED")
        print('{"ok": false}')
    print("=" * 60)
    
    return 0 if ok else 1


if __name__ == "__main__":
    exit(main())
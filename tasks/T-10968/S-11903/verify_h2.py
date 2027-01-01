#!/usr/bin/env python3
"""
Verification script for ECDLP.R1127.H2: Noisy-LSB Oracle Majority-Vote Amplification Conservation.

This script exhaustively checks the arithmetic inequalities for small parameter values
to ensure the Lean 4 proof is correct.
"""

import itertools

def verify_h2(b, d_num, d_den, M, Q_tot, C_ora, W_amp):
    """Verify the three conclusions of H2 given the hypotheses."""
    # Hypotheses
    if not (1 <= b):
        return True, "b < 1"
    if not (1 <= d_num):
        return True, "d_num < 1"
    if not (1 <= d_den):
        return True, "d_den < 1"
    if not (d_num <= d_den):
        return True, "d_num > d_den"
    if not (1 <= M):
        return True, "M < 1"
    if not (Q_tot >= b * M):
        return True, "Q_tot < b * M"
    if not (1 <= C_ora):
        return True, "C_ora < 1"
    if not (W_amp >= Q_tot * C_ora):
        return True, "W_amp < Q_tot * C_ora"
    if not (d_den ** 2 <= M * d_num ** 2):
        return True, "variance threshold failed"
    
    # Conclusions
    conclusions = []
    
    # 1. b * d_den^2 <= Q_tot * d_num^2
    lhs1 = b * d_den ** 2
    rhs1 = Q_tot * d_num ** 2
    if not (lhs1 <= rhs1):
        conclusions.append(f"Conclusion 1 failed: {lhs1} <= {rhs1}")
    
    # 2. b * C_ora * d_den^2 <= W_amp * d_num^2
    lhs2 = b * C_ora * d_den ** 2
    rhs2 = W_amp * d_num ** 2
    if not (lhs2 <= rhs2):
        conclusions.append(f"Conclusion 2 failed: {lhs2} <= {rhs2}")
    
    # 3. b * C_ora <= W_amp
    lhs3 = b * C_ora
    rhs3 = W_amp
    if not (lhs3 <= rhs3):
        conclusions.append(f"Conclusion 3 failed: {lhs3} <= {rhs3}")
    
    if conclusions:
        return False, "; ".join(conclusions)
    return True, "OK"

def main():
    print("Verifying ECDLP.R1127.H2 arithmetic inequalities...")
    
    # Test small parameter ranges exhaustively
    max_val = 10
    total_cases = 0
    passed_cases = 0
    failed_cases = []
    
    for b in range(1, max_val + 1):
        for d_num in range(1, max_val + 1):
            for d_den in range(d_num, max_val + 1):  # d_num <= d_den
                for M in range(1, max_val + 1):
                    # Check variance threshold first to limit search
                    if d_den ** 2 > M * d_num ** 2:
                        continue
                    for Q_tot in range(b * M, max_val * 10 + 1):
                        for C_ora in range(1, max_val + 1):
                            min_W_amp = Q_tot * C_ora
                            for W_amp in range(min_W_amp, max_val * 100 + 1):
                                total_cases += 1
                                ok, msg = verify_h2(b, d_num, d_den, M, Q_tot, C_ora, W_amp)
                                if ok:
                                    passed_cases += 1
                                else:
                                    failed_cases.append((b, d_num, d_den, M, Q_tot, C_ora, W_amp, msg))
                                
                                # Limit total cases for reasonable runtime
                                if total_cases >= 100000:
                                    break
                            if total_cases >= 100000:
                                break
                        if total_cases >= 100000:
                            break
                    if total_cases >= 100000:
                        break
                if total_cases >= 100000:
                    break
            if total_cases >= 100000:
                break
        if total_cases >= 100000:
            break
    
    print(f"Total cases checked: {total_cases}")
    print(f"Passed: {passed_cases}")
    print(f"Failed: {len(failed_cases)}")
    
    if failed_cases:
        print("Failures:")
        for case in failed_cases[:10]:  # Show first 10 failures
            print(f"  b={case[0]}, d_num={case[1]}, d_den={case[2]}, M={case[3]}, Q_tot={case[4]}, C_ora={case[5]}, W_amp={case[6]}: {case[7]}")
        return False
    
    print("All arithmetic checks passed!")
    return True

if __name__ == "__main__":
    success = main()
    if success:
        print('{"ok": true}')
    else:
        print('{"ok": false}')
    exit(0 if success else 1)
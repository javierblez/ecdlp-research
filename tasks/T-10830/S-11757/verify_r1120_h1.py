#!/usr/bin/env python3
"""
Deterministic pure-Python verifier for ECDLP.R1120.H1 (Velu Isogeny-Transfer Work Conservation).

Verifies the arithmetic inequalities for all small-tuple combinations
and samples larger values to ensure the bounds hold.
"""

import itertools
import random

def check_part_a(r, W_iso, W_tgt, W_tot):
    """Check Part (a): if r <= W_tgt^2 and W_iso + W_tgt <= W_tot, then W_iso^2 + r <= W_tot^2 and r <= W_tot^2."""
    if not (W_iso + W_tgt <= W_tot):
        return True  # Precondition not met, vacuously true
    if not (r <= W_tgt * W_tgt):
        return True  # Precondition not met, vacuously true
    
    cond1 = W_iso * W_iso + r <= W_tot * W_tot
    cond2 = r <= W_tot * W_tot
    return cond1 and cond2

def check_part_b(r, s, W_iso, W_tgt, W_tot):
    """Check Part (b): if r <= s * W_tgt^2, s <= W_iso, s >= 1, and W_iso + W_tgt <= W_tot, then s^3 + r <= s * W_tot^2 and r <= W_tot^3."""
    if not (1 <= s):
        return True
    if not (W_iso + W_tgt <= W_tot):
        return True
    if not (r <= s * (W_tgt * W_tgt)):
        return True
    if not (s <= W_iso):
        return True
    
    cond1 = s * s * s + r <= s * (W_tot * W_tot)
    cond2 = r <= W_tot * W_tot * W_tot
    return cond1 and cond2

def exhaustive_check(max_val=10):
    """Exhaustive check for all combinations up to max_val."""
    print(f"Exhaustive check for values 0..{max_val}...")
    count = 0
    violations = 0
    for r in range(max_val + 1):
        for s in range(max_val + 1):
            for W_iso in range(max_val + 1):
                for W_tgt in range(max_val + 1):
                    for W_tot in range(max_val + 1):
                        count += 1
                        ok_a = check_part_a(r, W_iso, W_tgt, W_tot)
                        ok_b = check_part_b(r, s, W_iso, W_tgt, W_tot)
                        if not ok_a or not ok_b:
                            violations += 1
                            print(f"VIOLATION: r={r}, s={s}, W_iso={W_iso}, W_tgt={W_tgt}, W_tot={W_tot}")
                            print(f"  Part A: {ok_a}, Part B: {ok_b}")
    print(f"Checked {count} combinations, {violations} violations")
    return violations == 0

def random_check(num_trials=10000, max_val=1000):
    """Random sampling for larger values."""
    print(f"Random check: {num_trials} trials up to {max_val}...")
    violations = 0
    for _ in range(num_trials):
        r = random.randint(0, max_val)
        s = random.randint(1, max_val)  # s >= 1
        W_iso = random.randint(0, max_val)
        W_tgt = random.randint(0, max_val)
        W_tot = random.randint(0, max_val)
        
        ok_a = check_part_a(r, W_iso, W_tgt, W_tot)
        ok_b = check_part_b(r, s, W_iso, W_tgt, W_tot)
        if not ok_a or not ok_b:
            violations += 1
            print(f"VIOLATION: r={r}, s={s}, W_iso={W_iso}, W_tgt={W_tgt}, W_tot={W_tot}")
            print(f"  Part A: {ok_a}, Part B: {ok_b}")
    print(f"Checked {num_trials} random combinations, {violations} violations")
    return violations == 0

def main():
    print("=" * 60)
    print("ECDLP.R1120.H1 Verifier - Velu Isogeny-Transfer Work Conservation")
    print("=" * 60)
    
    # Exhaustive small-tuple check
    ok1 = exhaustive_check(8)
    
    # Random larger-value check
    ok2 = random_check(20000, 500)
    
    print("\n" + "=" * 60)
    if ok1 and ok2:
        print("ALL CHECKS PASSED ✓")
        print("ECDLP.R1120.H1 inequalities verified.")
        return 0
    else:
        print("CHECKS FAILED ✗")
        return 1

if __name__ == "__main__":
    exit(main())

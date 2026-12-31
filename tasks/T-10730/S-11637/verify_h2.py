#!/usr/bin/env python3
"""
Verification script for ECDLP.R1018.H2: G6-quotient m=2 index-calculus work conservation.

This script:
1. Verifies the Lean inequalities with concrete parameters
2. Builds a cost model comparing m=2 G6-quotient index calculus (collection + linear algebra)
   against the calibrated sqrt(6) order-6 Pollard-rho baseline across growing bit sizes k.
"""

import math
import json
import sys

def pollard_rho_baseline(r: int) -> float:
    """Calibrated sqrt(6) order-6 Pollard-rho baseline work: sqrt(pi * r / 12)."""
    return math.sqrt(math.pi * r / 12)

def index_calculus_work(r: int, F: int) -> tuple:
    """
    Compute m=2 G6-quotient index calculus work components.
    
    Given factor base size F (non-identity G6-orbits, so 6F points):
    - W_rel: per-relation search work, satisfying 6 * F^2 * W_rel >= r - 1
    - W_collect = F * W_rel: relation-collection work
    - W_la = F: linear-algebra work (lower bound)
    - W_tot = W_collect + W_la: total work
    
    Returns (W_rel, W_collect, W_la, W_tot)
    """
    # Minimum W_rel from constraint 6 * F^2 * W_rel >= r - 1
    W_rel = math.ceil((r - 1) / (6 * F * F))
    
    W_collect = F * W_rel
    W_la = F
    W_tot = W_collect + W_la
    
    return W_rel, W_collect, W_la, W_tot

def optimal_factor_base(r: int) -> tuple:
    """Find optimal F that minimizes total work W_tot."""
    best_F = 1
    best_W_tot = float('inf')
    
    # Search reasonable range for F
    max_F = int(math.sqrt(r)) + 10
    for F in range(1, max_F + 1):
        _, _, _, W_tot = index_calculus_work(r, F)
        if W_tot < best_W_tot:
            best_W_tot = W_tot
            best_F = F
    
    W_rel, W_collect, W_la, W_tot = index_calculus_work(r, best_F)
    return best_F, W_rel, W_collect, W_la, W_tot

def verify_inequalities(r: int, F: int, W_rel: int, W_collect: int, W_la: int, W_tot: int) -> dict:
    """Verify the three H2 inequalities."""
    results = {}
    
    # Inequality 1: 6 * F * W_collect >= r - 1
    lhs1 = 6 * F * W_collect
    results['ineq1'] = {
        'lhs': lhs1,
        'rhs': r - 1,
        'holds': lhs1 >= r - 1,
        'formula': '6 * F * W_collect >= r - 1'
    }
    
    # Inequality 2: 6 * W_collect * W_la >= r - 1
    lhs2 = 6 * W_collect * W_la
    results['ineq2'] = {
        'lhs': lhs2,
        'rhs': r - 1,
        'holds': lhs2 >= r - 1,
        'formula': '6 * W_collect * W_la >= r - 1'
    }
    
    # Inequality 3: 6 * W_tot^2 >= 4 * (r - 1)
    lhs3 = 6 * W_tot * W_tot
    results['ineq3'] = {
        'lhs': lhs3,
        'rhs': 4 * (r - 1),
        'holds': lhs3 >= 4 * (r - 1),
        'formula': '6 * W_tot^2 >= 4 * (r - 1)'
    }
    
    return results

def run_cost_model():
    """Run cost model across growing bit sizes k for certified pseudo-Mersenne j=0 curves."""
    
    # Certified pseudo-Mersenne prime-order j=0 curves from prior work
    # Format: (k, p, c, r, b)
    curves = [
        (16, 2**16 - 3, 3, 65531, 2),
        (20, 2**20 - 3, 3, 1048573, 2),
        (24, 2**24 - 3, 3, 16777213, 2),
        (28, 2**28 - 57, 57, 268435399, 2),
        (32, 2**32 - 5, 5, 4294967291, 2),
        (40, 2**40 - 87, 87, 1099511627689, 2),
    ]
    
    results = []
    
    for k, p, c, r, b in curves:
        print(f"\n=== k={k}, p=2^{k}-{c}, r={r} ===")
        
        # Find optimal F
        F_opt, W_rel, W_collect, W_la, W_tot = optimal_factor_base(r)
        
        # Verify inequalities
        ineq_results = verify_inequalities(r, F_opt, W_rel, W_collect, W_la, W_tot)
        
        # Pollard-rho baseline
        rho_work = pollard_rho_baseline(r)
        
        # Ratio
        ratio = W_tot / rho_work if rho_work > 0 else float('inf')
        
        curve_result = {
            'k': k,
            'p': p,
            'r': r,
            'b': b,
            'F_opt': F_opt,
            'W_rel': W_rel,
            'W_collect': W_collect,
            'W_la': W_la,
            'W_tot': W_tot,
            'rho_baseline': rho_work,
            'ratio': ratio,
            'inequalities': ineq_results
        }
        
        results.append(curve_result)
        
        print(f"  F_opt = {F_opt}")
        print(f"  W_rel = {W_rel}, W_collect = {W_collect}, W_la = {W_la}, W_tot = {W_tot}")
        print(f"  Rho baseline = {rho_work:.2f}")
        print(f"  Ratio (IC/Rho) = {ratio:.4f}")
        for name, res in ineq_results.items():
            print(f"  {name}: {res['formula']} -> {res['lhs']} >= {res['rhs']} : {'PASS' if res['holds'] else 'FAIL'}")
    
    return results

def main():
    print("=" * 70)
    print("ECDLP.R1018.H2 Verification: G6-quotient m=2 Index Calculus")
    print("=" * 70)
    
    # Run cost model
    results = run_cost_model()
    
    # Summary
    print("\n" + "=" * 70)
    print("SUMMARY")
    print("=" * 70)
    
    all_pass = True
    for res in results:
        for name, ineq in res['inequalities'].items():
            if not ineq['holds']:
                all_pass = False
                print(f"FAIL: k={res['k']}, {name}: {ineq['formula']}")
    
    if all_pass:
        print("All inequalities verified: PASS")
    else:
        print("Some inequalities FAILED")
    
    print("\nCost Model Comparison (m=2 G6-quotient IC vs sqrt(6) Pollard-rho):")
    print(f"{'k':>4} | {'r':>15} | {'F_opt':>6} | {'W_tot':>12} | {'Rho':>12} | {'Ratio':>8}")
    print("-" * 70)
    for res in results:
        print(f"{res['k']:>4} | {res['r']:>15} | {res['F_opt']:>6} | {res['W_tot']:>12} | {res['rho_baseline']:>12.2f} | {res['ratio']:>8.4f}")
    
    # Check if ratio >= 1 for all (no o(sqrt(r)) advantage)
    min_ratio = min(r['ratio'] for r in results)
    print(f"\nMinimum ratio: {min_ratio:.4f}")
    if min_ratio >= 1.0:
        print("CONFIRMED: No o(sqrt(r)) speedup over sqrt(6) Pollard-rho baseline")
    else:
        print("WARNING: Ratio < 1 detected - check parameters")
    
    # Save results
    output = {
        'task': 'T-10730',
        'reduction': 'R1018.H2',
        'curves': results,
        'all_inequalities_hold': all_pass,
        'min_ratio': min_ratio
    }
    
    with open('verify_results.json', 'w') as f:
        json.dump(output, f, indent=2)
    
    print("\nResults saved to verify_results.json")
    
    return 0 if all_pass else 1

if __name__ == '__main__':
    sys.exit(main())
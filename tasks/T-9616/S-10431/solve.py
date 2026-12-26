#!/usr/bin/env python3
"""
T-9616: Test Macaulay-matrix rank of symmetric-compressed Semaev S_3 systems
on j = 0 (a = 0) vs. general E/F_p.

Tests whether the vanishing of a = 0 on j = 0 curves causes any Macaulay-matrix
rank drop or early degree-of-regularity collapse compared to general curves.

See TASK.md for full details.
"""

import numpy as np
from collections import defaultdict


# --- Parameters ---
PRIMES = [1009, 4001, 8009]
CURVES = {
    "j=0_a0": {"a": 0, "b": 7},       # y^2 = x^3 + 7
    "general_a1": {"a": 1, "b": 27},   # y^2 = x^3 + x + 25  (wait, b=27 per task)
}
# Actually from task: E^(0): y^2 = x^3 + 7 (a=0, b=7), E^(1): y^2 = x^3 + x + 27 (a=1, b=27)
CURVES = {
    "j=0_a0": {"a": 0, "b": 7},
    "general_a1": {"a": 1, "b": 27},
}
DETERMINISTIC_COEFFS = [1, 1, 1, 1, 1]  # c1, c2, c3, c4, c5 for F_2
SEED = 42  # fixed seed for deterministic x_R selection
DEGREES = [2, 3, 4]
TARGET_X_PER_CURVE = 50

# Generic regular-sequence ranks
GENERIC_RANKS = {2: 2, 3: 6, 4: 11}


# --- Polynomial helpers ---

def semaive_tilde(e1, e2, x_R, a, b):
    """
    Compute S_3_tilde(e_1, e_2; x_R) = (e_1^2 - 4 e_2) * x_R^2
        - 2*(e_1*e_2 + a*e_1 + 2*b) * x_R
        + (e_2 - a)^2 - 4*b*e_1
    Returns the polynomial expressed as a dict {(i,j): coefficient} for e_1^i e_2^j.
    """
    # Expand manually:
    # = x_R^2 * e_1^2 - 4*x_R^2 * e_2 - 2*x_R * e_1*e_2 - 2*a*x_R * e_1 - 4*b*x_R
    #   + e_2^2 - 2*a * e_2 + a^2 - 4*b * e_1
    coeff = defaultdict(int)
    # e_1^2 term
    coeff[(2, 0)] += x_R**2
    # e_1*e_2 term
    coeff[(1, 1)] += -2 * x_R
    # e_2^2 term
    coeff[(0, 2)] += 1
    # e_1 term: -2*a*x_R - 4*b
    coeff[(1, 0)] += -2 * a * x_R - 4 * b
    # e_2 term: -4*x_R^2 - 2*a
    coeff[(0, 1)] += -4 * x_R**2 - 2 * a
    # constant term: a^2 - 4*b*x_R
    coeff[(0, 0)] += a**2 - 4 * b * x_R
    return coeff


def F2_poly(e1, e2, c):
    """
    F_2(e_1, e_2) = e_1^2 + c1*e_1*e_2 + c2*e_2^2 + c3*e_1 + c4*e_2 + c5
    c = [c1, c2, c3, c4, c5]
    Returns dict {(i,j): coefficient}.
    """
    c1, c2, c3, c4, c5 = c
    coeff = defaultdict(int)
    coeff[(2, 0)] += 1      # e_1^2
    coeff[(1, 1)] += c1      # e_1*e_2
    coeff[(0, 2)] += c2      # e_2^2
    coeff[(1, 0)] += c3      # e_1
    coeff[(0, 1)] += c4      # e_2
    coeff[(0, 0)] += c5      # constant
    return coeff


def poly_to_row(poly, basis, prime):
    """
    Convert a polynomial (dict {(i,j): coeff}) to a row vector
    over the given basis of monomials e_1^i e_2^j with i+j <= max_degree.
    Returns a list of coefficients matching the basis order.
    """
    row = [0] * len(basis)
    for (i, j), coeff in poly.items():
        if (i, j) in basis:
            row[basis[(i, j)]] = coeff % prime
    return row


def generate_monomials(max_degree):
    """
    Generate all monomials e_1^i e_2^j with i+j <= max_degree.
    Returns a dict mapping (i,j) -> index.
    """
    basis = {}
    idx = 0
    for d in range(max_degree + 1):
        for i in range(d + 1):
            j = d - i
            basis[(i, j)] = idx
            idx += 1
    return basis


def generate_multipliers(max_degree):
    """
    Generate all monomials e_1^k e_2^l with k+l <= max_degree.
    Returns a list of (k, l) tuples.
    """
    mults = []
    for s in range(max_degree + 1):
        for k in range(s + 1):
            l = s - k
            mults.append((k, l))
    return mults


def compute_macaulay_matrix(F1_poly, F2_poly, d, prime, basis, multipliers):
    """
    Compute the Macaulay matrix M_d for degree d.
    
    Rows: for each multiplier m of degree <= d-2, and for each polynomial (F1, F2),
          compute m * F and express in the basis.
    
    Columns: basis monomials e_1^i e_2^j with i+j <= d.
    
    Returns a numpy array over F_p.
    """
    num_rows = 2 * len(multipliers)  # 2 polynomials * number of multipliers
    num_cols = len(basis)
    matrix = np.zeros((num_rows, num_cols), dtype=int)
    
    for row_idx, (k, l) in enumerate(multipliers):
        # Multiplier m = e_1^k e_2^l
        # For F1
        F1_mul = multiply_poly(F1_poly, (k, l))
        row_F1 = poly_to_row(F1_mul, basis, prime)
        matrix[row_idx] = row_F1
        
        # For F2
        F2_mul = multiply_poly(F2_poly, (k, l))
        row_F2 = poly_to_row(F2_mul, basis, prime)
        matrix[row_idx + len(multipliers)] = row_F2
    
    return matrix


def multiply_poly(poly, multiplier_degrees):
    """
    Multiply a polynomial by e_1^k e_2^l.
    poly: dict {(i,j): coefficient}
    multiplier_degrees: (k, l) - single multiplier
    Returns new polynomial dict.
    """
    k, l = multiplier_degrees
    result = defaultdict(int)
    for (i, j), coeff in poly.items():
        result[(i + k, j + l)] += coeff
    return result


def gaussian_elimination_rank(matrix, prime):
    """
    Compute the rank of a matrix over F_p using Gaussian elimination.
    Returns the rank.
    """
    m = matrix.shape[0]
    n = matrix.shape[1]
    mat = matrix.copy() % prime
    # Convert to Python ints to avoid numpy/pow issues
    mat = [[int(mat[r, c]) for c in range(n)] for r in range(m)]
    rank = 0
    col = 0
    while col < n and rank < m:
        # Find pivot
        pivot_row = None
        for row in range(rank, m):
            if mat[row][col] % prime != 0:
                pivot_row = row
                break
        if pivot_row is None:
            col += 1
            continue
        # Swap rows
        mat[rank], mat[pivot_row] = mat[pivot_row], mat[rank]
        # Eliminate below
        for row in range(rank + 1, m):
            if mat[row][col] % prime != 0:
                factor = mat[row][col] * pow(mat[rank][col], -1, prime) % prime
                for c in range(col, n):
                    mat[row][c] = (mat[row][c] - factor * mat[rank][c]) % prime
        rank += 1
        col += 1
    return rank


def generate_deterministic_xRs(prime, curve_name, seed=42):
    """
    Generate 50 deterministic random x_R in F_p^* using a fixed seed.
    x_R must be nonzero.
    Uses a simple LCG-style deterministic generation.
    """
    import random
    rnd = random.Random(seed)
    xRs = set()
    while len(xRs) < TARGET_X_PER_CURVE:
        # Generate a random number in [1, prime-1]
        x = rnd.randint(1, prime - 1)
        xRs.add(x)
    return sorted(xRs)


def main():
    print("=" * 70)
    print("T-9616: Macaulay-matrix rank of symmetric-compressed S_3 systems")
    print("=" * 70)
    
    all_results = {}
    
    for p in PRIMES:
        print(f"\n--- Prime field F_{p} ---")
        for curve_name, curve in CURVES.items():
            a = curve["a"]
            b = curve["b"]
            print(f"\n  Curve: {curve_name} (a={a}, b={b})")
            
            xRs = generate_deterministic_xRs(p, curve_name)
            
            curve_results = {"d2_ranks": [], "d3_ranks": [], "d4_ranks": []}
            
            for idx, x_R in enumerate(xRs):
                # Build polynomial coefficient dicts
                F1 = semaive_tilde(0, 0, x_R, a, b)  # we'll evaluate at monomial level
                F2 = F2_poly(0, 0, DETERMINISTIC_COEFFS)
                
                # Generate basis and multipliers for each degree
                for d in DEGREES:
                    basis = generate_monomials(d)
                    multipliers = generate_multipliers(d - 2)  # degree <= d-2
                    
                    # Build Macaulay matrix
                    F1_poly = semaive_tilde(0, 0, x_R, a, b)
                    F2_poly_expr = F2_poly(0, 0, DETERMINISTIC_COEFFS)
                    
                    M = compute_macaulay_matrix(F1_poly, F2_poly_expr, d, p, basis, multipliers)
                    
                    # Compute rank
                    rank = gaussian_elimination_rank(M, p)
                    
                    # Track per-degree results
                    if d == 2:
                        curve_results["d2_ranks"].append(rank)
                    elif d == 3:
                        curve_results["d3_ranks"].append(rank)
                    elif d == 4:
                        curve_results["d4_ranks"].append(rank)
                
                if (idx + 1) % 10 == 0:
                    print(f"    x_R {idx+1}/{TARGET_X_PER_CURVE} done...")
            
            all_results[(p, curve_name)] = curve_results
            print(f"  Results: d2 ranks={curve_results['d2_ranks'][:3]}... (first 3)")
            print(f"           d3 ranks={curve_results['d3_ranks'][:3]}... (first 3)")
            print(f"           d4 ranks={curve_results['d4_ranks'][:3]}... (first 3)")
    
    # --- Analyze and compare ---
    print("\n" + "=" * 70)
    print("ANALYSIS & VERDICT")
    print("=" * 70)
    
    for p in PRIMES:
        print(f"\nF_{p}:")
        for curve_name in CURVES:
            r = all_results[(p, curve_name)]
            a = CURVES[curve_name]["a"]
            print(f"  {curve_name} (a={a}):")
            print(f"    d2 ranks: {r['d2_ranks']}")
            print(f"    d3 ranks: {r['d3_ranks']}")
            print(f"    d4 ranks: {r['d4_ranks']}")
            
            # Check if all ranks match generic
            d2_all_ok = all(r2 == GENERIC_RANKS[2] for r2 in r["d2_ranks"])
            d3_all_ok = all(r3 == GENERIC_RANKS[3] for r3 in r["d3_ranks"])
            d4_all_ok = all(r4 == GENERIC_RANKS[4] for r4 in r["d4_ranks"])
            
            print(f"    d2 match generic: {d2_all_ok} (expected {GENERIC_RANKS[2]})")
            print(f"    d3 match generic: {d3_all_ok} (expected {GENERIC_RANKS[3]})")
            print(f"    d4 match generic: {d4_all_ok} (expected {GENERIC_RANKS[4]})")
            
            # Compare j=0 vs general
            # We'll compare later after all curves processed
    
    # Final verdict
    print("\n" + "=" * 70)
    print("VERDICT")
    print("=" * 70)
    
    # Check hypothesis: ranks identical for j=0 and general, matching generic
    hypothesis_confirmed = True
    hypothesis_details = []
    
    for p in PRIMES:
        for curve_name in CURVES:
            r = all_results[(p, curve_name)]
            a = CURVES[curve_name]["a"]
            d2_ok = all(r2 == GENERIC_RANKS[2] for r2 in r["d2_ranks"])
            d3_ok = all(r3 == GENERIC_RANKS[3] for r3 in r["d3_ranks"])
            d4_ok = all(r4 == GENERIC_RANKS[4] for r4 in r["d4_ranks"])
            
            status = "CONFIRMS" if (d2_ok and d3_ok and d4_ok) else "REFUTES"
            if not (d2_ok and d3_ok and d4_ok):
                hypothesis_confirmed = False
            hypothesis_details.append(f"  F_{p} {curve_name} (a={a}): d2={d2_ok}, d3={d3_ok}, d4={d4_ok} -> {status}")
    
    # Also compare j=0 vs general rank equivalence
    print("\nCross-curve comparison (j=0 vs general):")
    for p in PRIMES:
        j0_d2 = all(r2 == GENERIC_RANKS[2] for r2 in all_results[(p, "j=0_a0")]["d2_ranks"])
        gen_d2 = all(r2 == GENERIC_RANKS[2] for r2 in all_results[(p, "general_a1")]["d2_ranks"])
        j0_d3 = all(r3 == GENERIC_RANKS[3] for r3 in all_results[(p, "j=0_a0")]["d3_ranks"])
        gen_d3 = all(r3 == GENERIC_RANKS[3] for r3 in all_results[(p, "general_a1")]["d3_ranks"])
        j0_d4 = all(r4 == GENERIC_RANKS[4] for r4 in all_results[(p, "j=0_a0")]["d4_ranks"])
        gen_d4 = all(r4 == GENERIC_RANKS[4] for r4 in all_results[(p, "general_a1")]["d4_ranks"])
        
        match_d2 = j0_d2 == gen_d2
        match_d3 = j0_d3 == gen_d3
        match_d4 = j0_d4 == gen_d4
        
        print(f"  F_{p}: d2 match={match_d2} (j=0: all={j0_d2}, general: all={gen_d2}), "
              f"d3 match={match_d3} (j=0: all={j0_d3}, general: all={gen_d3}), "
              f"d4 match={match_d4} (j=0: all={j0_d4}, general: all={gen_d4})")
    
    if hypothesis_confirmed:
        print("\nRESULT: HYPOTHESIS CONFIRMED")
        print("      Across all p in {1009, 4001, 8009} and 50 random x_R per curve,")
        print("      the Macaulay matrix ranks for {S_3_tilde, F_2} at degrees d=2,3,4")
        print("      are identical for j=0 (a=0) and general (a!=0) curves,")
        print("      and all ranks match the generic regular-sequence expectation (2,6,11).")
    else:
        print("\nRESULT: HYPOTHESIS REFUTED")
        print("      Some ranks differ between j=0 and general curves,")
        print("      or some ranks deviate from the generic expectation.")
        for detail in hypothesis_details:
            print(detail)
    
    return all_results


if __name__ == "__main__":
    results = main()
#!/usr/bin/env python3
"""
T-9616: Test Macaulay-matrix rank of symmetric-compressed Semaev S_3 systems
on j = 0 (a = 0) vs. general E/F_p.

Hypothesis: The exact F_p-rank of Macaulay matrices at degrees d in {2,3,4}
for the symmetric-compressed Semaev S_3 system is identical for j=0 (a=0)
and general (a!=0) curves, matching generic Bézout-regularity rank (2,6,11).
"""

import numpy as np
from collections import defaultdict

# ============================================================
# Parameters
# ============================================================
P_VALUES = [1009, 4001, 8009]
CURVES = {
    "j0_a0": {"a": 0, "b": 7, "label": "j=0 (a=0)"},
    "general_a1": {"a": 1, "b": 27, "label": "general (a!=0)"},
}
DEGREES = [2, 3, 4]
N_TARGETS = 50
SEED = 1234  # fixed seed for deterministic targets

# Generic expected ranks for a regular sequence of two quadrics in F_p[e1, e2]
EXPECTED_RANKS = {2: 2, 3: 6, 4: 11}


# ============================================================
# Generate all monomials e1^i * e2^j with i+j <= max_deg, ordered
# ============================================================
def generate_monomials_max_deg(max_deg):
    monoms = []
    for total in range(max_deg + 1):
        for i in range(total + 1):
            j = total - i
            monoms.append((i, j))
    return monoms


# ============================================================
# Build the Semaiv third summation polynomial F1(e1,e2) = S_3_tilde(e1,e2; x_R)
#    = (e1^2 - 4*e2)*x_R^2 - 2*(e1*e2 + a*e1 + 2*b)*x_R + (e2 - a)^2 - 4*b*e1
# Returned as dict: {(exp_e1, exp_e2): coefficient mod p}
# ============================================================
def build_F1_dict(x_R, a, b, p):
    terms = defaultdict(int)
    # x_R^2 * e1^2
    terms[(2, 0)] = (terms[(2, 0)] + x_R**2) % p
    # -4*x_R^2 * e2
    terms[(0, 1)] = (terms[(0, 1)] - 4 * x_R**2) % p
    # -2*x_R * e1*e2
    terms[(1, 1)] = (terms[(1, 1)] - 2 * x_R) % p
    # -2*a*x_R * e1
    terms[(1, 0)] = (terms[(1, 0)] - 2 * a * x_R) % p
    # -4*b*x_R (constant term)
    terms[(0, 0)] = (terms[(0, 0)] - 4 * b * x_R) % p
    # + e2^2
    terms[(0, 2)] = (terms[(0, 2)] + 1) % p
    # -2*a * e2
    terms[(0, 1)] = (terms[(0, 1)] - 2 * a) % p
    # + a^2 (constant)
    terms[(0, 0)] = (terms[(0, 0)] + a**2) % p
    # -4*b * e1
    terms[(1, 0)] = (terms[(1, 0)] - 4 * b) % p
    # Remove zero coefficients
    return {k: v for k, v in dict(terms).items() if v != 0}


# ============================================================
# Multiply a monomial e1^a * e2^b by a polynomial given in dict form.
# Input: m_exp = (a, b), poly_dict = {(exp_e1, exp_e2): coefficient}
# Output: new polynomial dict representing the product (mod p)
# ============================================================
def monomial_product(m_exp, poly_dict, p):
    result = defaultdict(int)
    for (c1, c2), coeff in poly_dict.items():
        new_exp = (m_exp[0] + c1, m_exp[1] + c2)
        result[new_exp] = (result[new_exp] + coeff) % p
    return {k: v for k, v in result.items() if v != 0}


# ============================================================
# Build the Macaulay matrix M_d over F_p
# ============================================================
def build_macaulay_matrix(F1_dict, F2_dict, d, p):
    """
    Build the Macaulay matrix M_d for the system {F1, F2} at degree d
    over F_p.
    
    Rows: m * F1 and m * F2 for all monomials m of degree <= d-2
    Columns: all monomials of degree <= d
    
    Returns list of row vectors (each a list of coefficients mod p).
    """
    mult_deg = d - 2
    multiplier_monomials = generate_monomials_max_deg(mult_deg)
    col_monomials = generate_monomials_max_deg(d)
    
    col_idx = {m: i for i, m in enumerate(col_monomials)}
    
    rows = []
    
    for m_exp in multiplier_monomials:
        # m * F1
        prod1 = monomial_product(m_exp, F1_dict, p)
        row1 = [0] * len(col_monomials)
        for (c1, c2), coeff in prod1.items():
            if (c1, c2) in col_idx:
                row1[col_idx[(c1, c2)]] = coeff
        rows.append(row1)
        
        # m * F2
        prod2 = monomial_product(m_exp, F2_dict, p)
        row2 = [0] * len(col_monomials)
        for (c1, c2), coeff in prod2.items():
            if (c1, c2) in col_idx:
                row2[col_idx[(c1, c2)]] = coeff
        rows.append(row2)
    
    return rows


# ============================================================
# Gaussian elimination over F_p to compute matrix rank
# ============================================================
def compute_rank(matrix, p):
    """Compute the rank of a matrix over F_p using Gaussian elimination."""
    if not matrix:
        return 0
    
    m = len(matrix)      # number of rows
    n = len(matrix[0])   # number of columns
    
    # Work modulo p; ensure all entries are in [0, p-1]
    mat = [[matrix[i][j] % p for j in range(n)] for i in range(m)]
    
    rank = 0
    col = 0
    
    while col < n and rank < m:
        # Find pivot row
        pivot_row = None
        for r in range(rank, m):
            if mat[r][col] % p != 0:
                pivot_row = r
                break
        
        if pivot_row is None:
            col += 1
            continue
        
        # Swap rows
        mat[rank], mat[pivot_row] = mat[pivot_row], mat[rank]
        
        # Scale pivot row to make pivot = 1
        inv = pow(mat[rank][col], -1, p)  # modular inverse over F_p
        for j in range(col, n):
            mat[rank][j] = (mat[rank][j] * inv) % p
        
        # Eliminate all other rows (full elimination)
        for r in range(m):
            if r != rank and mat[r][col] % p != 0:
                factor = mat[r][col]
                for j in range(col, n):
                    mat[r][j] = (mat[r][j] - factor * mat[rank][j]) % p
        
        rank += 1
        col += 1
    
    return rank


# ============================================================
# Generate deterministic random x_R targets in F_p^*
# ============================================================
def generate_x_targets(p, n, seed):
    rng = np.random.default_rng(seed)
    targets = []
    for _ in range(n):
        val = int(rng.integers(1, p))  # in [1, p-1]
        targets.append(val)
    return targets


# ============================================================
# Generate deterministic nonzero F2 coefficients
# ============================================================
def generate_f2_coeffs(p, seed):
    rng = np.random.default_rng(seed + 42)
    coeffs = {}
    for name in ["c1", "c2", "c3", "c4", "c5"]:
        while True:
            val = int(rng.integers(1, p))
            if val % p != 0:
                coeffs[name] = val % p
                break
    return coeffs


# ============================================================
# Main experiment
# ============================================================
def main():
    print("=" * 70)
    print("T-9616: Macaulay-matrix rank of symmetric-compressed Semaev S_3")
    print("=" * 70)
    print(f"Prime fields: {P_VALUES}")
    print(f"Curves: {', '.join(c['label'] for c in CURVES.values())}")
    print(f"Degrees: {DEGREES}")
    print(f"Targets per curve: {N_TARGETS}")
    print(f"Fixed seed: {SEED}")
    print()
    
    all_results = {}
    
    for p in P_VALUES:
        print(f"--- Prime field F_{p} ---")
        p_results = {}
        
        for curve_name, curve_info in CURVES.items():
            a = curve_info["a"]
            b = curve_info["b"]
            label = curve_info["label"]
            
            print(f"\n  Curve: {label} (a={a}, b={b})")
            
            # Generate x_R targets (deterministic, same seed per prime)
            x_targets = generate_x_targets(p, N_TARGETS, SEED)
            
            # Generate F2 coefficients (deterministic, nonzero mod p)
            f2_coeffs = generate_f2_coeffs(p, SEED + 1000)
            c1, c2, c3, c4, c5 = (
                f2_coeffs["c1"],
                f2_coeffs["c2"],
                f2_coeffs["c3"],
                f2_coeffs["c4"],
                f2_coeffs["c5"],
            )
            
            # Build F2 polynomial dict (same for all x_R per curve/prime)
            F2_dict = {
                (2, 0): 1,        # e1^2
                (1, 1): c1,       # e1*e2
                (0, 2): c2,       # e2^2
                (1, 0): c3,       # e1
                (0, 1): c4,       # e2
                (0, 0): c5,       # constant
            }
            
            degree_results = {}
            
            for d in DEGREES:
                observed_ranks = {"j0": [], "general": []}
                
                for x_R in x_targets:
                    # Build F1 for this x_R
                    F1_dict = build_F1_dict(x_R, a, b, p)
                    
                    # Build Macaulay matrix M_d
                    rows = build_macaulay_matrix(F1_dict, F2_dict, d, p)
                    
                    # Compute rank
                    rank = compute_rank(rows, p)
                    observed_ranks["j0" if curve_name == "j0_a0" else "general"].append(rank)
                
                degree_results[d] = {
                    "observed_j0": observed_ranks["j0"],
                    "observed_general": observed_ranks["general"],
                    "expected": EXPECTED_RANKS[d],
                }
                
                # Print summary for this degree
                ranks_j0 = observed_ranks["j0"]
                ranks_gen = observed_ranks["general"]
                j0_mode = max(set(ranks_j0), key=ranks_j0.count) if ranks_j0 else "N/A"
                gen_mode = max(set(ranks_gen), key=ranks_gen.count) if ranks_gen else "N/A"
                j0_all_expected = all(r == EXPECTED_RANKS[d] for r in ranks_j0)
                gen_all_expected = all(r == EXPECTED_RANKS[d] for r in ranks_gen)
                
                print(f"    d={d}: "
                      f"j=0 ranks={ranks_j0} (mode={j0_mode}, all expected={j0_all_expected}), "
                      f"general ranks={ranks_gen} (mode={gen_mode}, all expected={gen_all_expected})")
                
                if not j0_all_expected or not gen_all_expected:
                    expected_d = EXPECTED_RANKS[d]
                    print(f"      *** WARNING: ranks differ from expected {expected_d} ***")
            
            p_results[curve_name] = degree_results
        
        all_results[p] = p_results
    
    # ============================================================
    # Final verdict
    # ============================================================
    print("\n" + "=" * 70)
    print("VERDICT")
    print("=" * 70)
    
    hypothesis_confirmed = True
    
    for p in P_VALUES:
        print(f"\nF_{p}:")
        for curve_name, curve_info in CURVES.items():
            label = curve_info["label"]
            print(f"  {label}:")
            for d in DEGREES:
                res = all_results[p][curve_name][d]
                j0_ok = all(r == EXPECTED_RANKS[d] for r in res["observed_j0"])
                gen_ok = all(r == EXPECTED_RANKS[d] for r in res["observed_general"])
                status_j0 = "OK" if j0_ok else "FAIL"
                status_gen = "OK" if gen_ok else "FAIL"
                print(f"    d={d}: j=0 {status_j0} (ranks: {res['observed_j0']}), "
                      f"general {status_gen} (ranks: {res['observed_general']}), "
                      f"expected={EXPECTED_RANKS[d]}")
                if not j0_ok or not gen_ok:
                    hypothesis_confirmed = False
    
    if hypothesis_confirmed:
        print("\n✓ HYPOTHESIS CONFIRMED:")
        print("  The exact F_p-rank of Macaulay matrices at degrees d in {2,3,4}")
        print("  for the symmetric-compressed Semaev S_3 system is identical for")
        print("  j=0 (a=0) and general (a!=0) curves, matching generic")
        print("  Bézout-regularity rank (2, 6, 11).")
    else:
        print("\n✗ HYPOTHESIS REFUTED:")
        print("  There is a systematic rank difference between j=0 and general curves.")
    
    return all_results


if __name__ == "__main__":
    results = main()
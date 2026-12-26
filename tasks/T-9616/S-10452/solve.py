#!/usr/bin/env python3
"""
T-9616: Test Macaulay-matrix rank of symmetric-compressed Semaev S_3 systems
"""
import json
import numpy
import hashlib
import random
from collections import defaultdict


# ============================================================
# Helpers: monomials and polynomial operations over F_p
# ============================================================

def monomials_upto_degree(d, n_vars=2):
    """Return list of (exponent_tuple) for monomials of degree <= d in n_vars variables.
    Uses graded ordering: degree 0, then degree 1, etc.
    """
    monoms = []
    for deg in range(d + 1):
        for i in range(deg + 1):
            j = deg - i
            monoms.append((i, j))
    return monoms


def poly_to_vector(poly_dict, monoms):
    """Convert a polynomial dict {(i,j): coeff} to a coefficient vector over F_p.
    poly_dict: mapping (i,j) -> coefficient in F_p
    monoms: list of (i,j) tuples as returned by monomials_upto_degree
    """
    n = len(monoms)
    vec = numpy.zeros(n, dtype=int)
    for pos, (i, j) in enumerate(monoms):
        if (i, j) in poly_dict:
            vec[pos] = poly_dict[(i, j)]
    return vec


def multiply_monomial_poly(i_j, poly_dict, p):
    """Multiply monomial e1^i e2^j by polynomial given as dict{(i,j): coeff}.
    Returns new polynomial dict."""
    i, j = i_j
    result = defaultdict(int)
    for (a, b), coeff in poly_dict.items():
        ni, nj = i + a, j + b
        result[(ni, nj)] = (result[(ni, nj)] + coeff) % p
    # Remove zero coefficients
    return {k: v for k, v in result.items() if v != 0}


# ============================================================
# Polynomial definitions
# ============================================================

def make_F1(a, b, x_R, p):
    """S_3_tilde(e_1, e_2; x_R) = (e_1^2 - 4 e_2) x_R^2 - 2(e_1 e_2 + a e_1 + 2b) x_R + (e_2 - a)^2 - 4b e_1
    Returns polynomial dict {(i,j): coeff mod p}.
    
    Full expansion:
      e_1^2:           x_R^2
      e_1*e_2:        -2*x_R
      e_2:             -4*x_R^2 - 2*a
      e_1:              -2*a*x_R - 4*b
      e_2^2:            1
      constant:        a^2 - 4*b*x_R
    """
    poly = {}
    poly[(2, 0)] = x_R * x_R % p        # e_1^2
    poly[(1, 1)] = (-2 * x_R) % p       # e_1*e_2
    poly[(0, 1)] = (-4 * x_R * x_R - 2 * a) % p   # e_2
    poly[(1, 0)] = (-2 * a * x_R - 4 * b) % p      # e_1
    poly[(0, 2)] = 1                      # e_2^2
    poly[(0, 0)] = (a * a - 4 * b * x_R) % p        # constant
    # Reduce all coefficients mod p (ensure positive)
    poly = {k: v % p for k, v in poly.items()}
    return poly


def make_F2(p, fixed_seed_val=0):
    """Make a generic quadratic F_2(e_1, e_2) = e_1^2 + c_1 e_1 e_2 + c_2 e_2^2 + c_3 e_1 + c_4 e_2 + c_5
    with deterministic nonzero coefficients mod p.
    """
    key = f"F2_{p}_{fixed_seed_val}"
    h = int(hashlib.md5(key.encode()).hexdigest()[:8], 16) % p
    # Ensure nonzero coefficients
    c1 = h % p
    if c1 == 0:
        c1 = 1
    c2 = (h * h + 1) % p
    if c2 == 0:
        c2 = 1
    c3 = (h * h * h + 2) % p
    if c3 == 0:
        c3 = 1
    c4 = (h * h * h * h + 3) % p
    if c4 == 0:
        c4 = 1
    c5 = (h + 5) % p
    if c5 == 0:
        c5 = 1
    
    poly = {}
    poly[(2, 0)] = 1  # e_1^2
    poly[(1, 1)] = c1  # e_1 e_2
    poly[(0, 2)] = c2  # e_2^2
    poly[(1, 0)] = c3  # e_1
    poly[(0, 1)] = c4  # e_2
    poly[(0, 0)] = c5  # constant
    return poly


# ============================================================
# Gaussian elimination over F_p
# ============================================================

def gaussian_elimination_rank(mat, p):
    """Compute rank of matrix over F_p using Gaussian elimination.
    mat: numpy array of ints (already mod p)
    Returns rank as integer."""
    m, n = mat.shape
    # Make a copy with plain Python ints
    A = numpy.array([[int(x) % p for x in row] for row in mat], dtype=numpy.int64)
    rank = 0
    col = 0
    while col < n and rank < m:
        # Find pivot
        pivot_row = None
        for row in range(rank, m):
            if A[row, col] % p != 0:
                pivot_row = row
                break
        if pivot_row is None:
            col += 1
            continue
        # Swap rows
        A[[rank, pivot_row]] = A[[pivot_row, rank]]
        # Eliminate below
        pivot_val = int(A[rank, col])
        # Compute modular inverse
        pivot_inv = pow(pivot_val, -1, p)
        for row in range(rank + 1, m):
            if A[row, col] % p != 0:
                factor = int(A[row, col]) * pivot_inv % p
                A[row, col:] = (A[row, col:] - factor * A[rank, col:]) % p
        rank += 1
        col += 1
    return rank


# ============================================================
# Main experiment
# ============================================================

def main():
    primes = [1009, 4001, 8009]
    # j=0 curve: y^2 = x^3 + 7 (a=0, b=7)
    # general curve: y^2 = x^3 + x + 27 (a=1, b=27)
    curves = {
        'j0_a0_b7': (0, 7),
        'general_a1_b27': (1, 27),
    }
    
    random.seed(42)  # fixed seed for reproducibility
    
    expected_ranks = {2: 2, 3: 6, 4: 11}
    
    results = {}
    
    for label, (a, b) in curves.items():
        results[label] = {}
        for p in primes:
            results[label][p] = {}
            # Generate 50 deterministic random x_R values in F_p^*
            rs = random.Random(42 + p * 1000 + list(curves.keys()).index(label))
            x_R_vals = []
            for i in range(50):
                # Deterministic x_R in F_p^*
                x = rs.randint(1, p - 1)
                x_R_vals.append(x)
            
            for d in [2, 3, 4]:
                # Monomials of degree <= d-2 for Macaulay construction
                mono_deg_leq = monomials_upto_degree(d - 2, n_vars=2)
                
                # Monomials of degree <= d for matrix columns
                mono_deg_cols = monomials_upto_degree(d, n_vars=2)
                n_cols = len(mono_deg_cols)
                
                # For each x_R, build the Macaulay matrix and compute its rank
                all_ranks = []
                for x_R in x_R_vals:
                    # F_1 polynomial
                    F1 = make_F1(a, b, x_R, p)
                    # F_2 polynomial (deterministic per p and x_R)
                    F2 = make_F2(p, fixed_seed_val=x_R)
                    
                    # Build rows: for each polynomial, multiply by all monomials m of degree <= d-2
                    rows = []
                    for poly in [F1, F2]:
                        for m_i_j in mono_deg_leq:
                            # Multiply m · F
                            prod = multiply_monomial_poly(m_i_j, poly, p)
                            # Convert to coefficient vector for degree <= d
                            vec = poly_to_vector(prod, mono_deg_cols)
                            rows.append(vec)
                    
                    # Matrix: rows x cols
                    if len(rows) == 0:
                        r = 0
                    else:
                        mat = numpy.vstack(rows) % p
                        r = gaussian_elimination_rank(mat, p)
                    all_ranks.append(r)
                
                # Summarize ranks across 50 x_R values
                unique_ranks = set(all_ranks)
                rank_counts = {rl: all_ranks.count(rl) for rl in unique_ranks}
                most_common_rank = max(rank_counts, key=rank_counts.get)
                
                results[label][p][d] = {
                    'ranks': all_ranks,
                    'most_common_rank': most_common_rank,
                    'rank_counts': rank_counts,
                    'expected': expected_ranks[d],
                    'all_match': all(r == expected_ranks[d] for r in all_ranks),
                    'min_rank': min(all_ranks),
                    'max_rank': max(all_ranks),
                }
                print(f"  {label} p={p} d={d}: most_common={most_common_rank} "
                      f"(expected={expected_ranks[d]}), all_match={all(r == expected_ranks[d] for r in all_ranks)}, "
                      f"ranks={sorted(set(all_ranks))}, counts={rank_counts}")
    
    # Print summary
    print("\n\n=== SUMMARY ===")
    for label in results:
        print(f"\n{label}:")
        for p in primes:
            print(f"  p={p}:")
            for d in [2, 3, 4]:
                r = results[label][p][d]
                print(f"    d={d}: most_common={r['most_common_rank']}, expected={r['expected']}, "
                      f"all_match={r['all_match']}, min={r['min_rank']}, max={r['max_rank']}, "
                      f"counts={r['rank_counts']}")
    
    # Save results
    with open('/workspace/T-9616/results.json', 'w') as f:
        json.dump(results, f, indent=2)
    
    return results


if __name__ == "__main__":
    results = main()
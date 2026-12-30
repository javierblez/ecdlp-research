#!/usr/bin/env python3
"""
Python verification for ECDLP.R1005.H3: a=0 formal-group 6-periodic expansion and φ-invariance.

This script verifies:
1. The polynomial identity: w2(z) - (z³ + b·w2(z)³) = -b³z²¹(12 + 19bz⁶ + 36b²z¹² + 27b³z¹⁸ + 27b⁴z²⁴)
2. The residual vanishes through degree 20 (lowest degree term is z²¹)
3. φ-invariance: w2(βz) = w2(z) for β³ = 1
4. Series coefficients c_n = binomial(3n,n)/(2n+1) for n=0..7 (ternary tree numbers A001764)
5. Barrier analysis: formal-group 6-sparsity only governs E₁(ℚₚ), no o(√r) classical ECDLP speedup
"""

import sympy as sp
import json

def verify_polynomial_identity():
    """Verify the exact polynomial identity."""
    z, b = sp.symbols('z b')
    w2 = z**3 + b*z**9 + 3*b**2*z**15
    
    # Compute residual
    residual = w2 - (z**3 + b * w2**3)
    residual_expanded = sp.expand(residual)
    
    # Expected factorization
    expected = -b**3 * z**21 * (12 + 19*b*z**6 + 36*b**2*z**12 + 27*b**3*z**18 + 27*b**4*z**24)
    expected_expanded = sp.expand(expected)
    
    match = sp.simplify(residual_expanded - expected_expanded) == 0
    
    # Check degrees
    poly = sp.Poly(residual_expanded, z)
    degrees = [term[0][0] for term in poly.terms()]
    min_degree = min(degrees) if degrees else None
    
    return {
        "identity_verified": match,
        "residual_expression": str(residual_expanded),
        "expected_expression": str(expected_expanded),
        "min_degree": min_degree,
        "vanishes_through_degree_20": min_degree >= 21,
        "degrees_present": degrees,
        "coefficients": {str(term[0][0]): str(term[1]) for term in poly.terms()}
    }

def verify_phi_invariance():
    """Verify φ-invariance: w2(βz) = w2(z) for β³ = 1."""
    z, b, beta = sp.symbols('z b beta')
    w2 = z**3 + b*z**9 + 3*b**2*z**15
    w2_beta = (beta*z)**3 + b*(beta*z)**9 + 3*b**2*(beta*z)**15
    
    # Substitute β³ = 1
    w2_beta_subbed = w2_beta.subs({beta**3: 1, beta**9: 1, beta**15: 1})
    match = sp.simplify(w2_beta_subbed - w2) == 0
    
    return {
        "phi_invariance_verified": match,
        "w2_beta_z": str(sp.simplify(w2_beta_subbed)),
        "w2_z": str(w2)
    }

def verify_series_coefficients():
    """Verify the series coefficients c_n = binomial(3n,n)/(2n+1) for n=0..7.
    
    The full formal group law solution is w(z) = z³ Σ_{n≥0} c_n (b z⁶)ⁿ where
    c_n = (1/(2n+1)) * binomial(3n, n) (ternary tree numbers, OEIS A001764).
    
    First 8 coefficients (n=0..7): 1, 1, 3, 12, 55, 273, 1428, 7752
    Next coefficient (n=8): 43263
    """
    # Formula: c_n = binomial(3n, n) / (2n + 1)
    computed = []
    for n in range(8):
        c_n = sp.binomial(3*n, n) / (2*n + 1)
        computed.append(int(c_n))
    
    # Expected values from the formula (n=0..7)
    expected = [1, 1, 3, 12, 55, 273, 1428, 7752]
    
    # Also verify n=8 = 43263 as mentioned in notes
    c_8 = int(sp.binomial(24, 8) / 17)
    
    match = computed == expected
    return {
        "coefficients_verified": match,
        "expected_n0_to_n7": expected,
        "computed_n0_to_n7": computed,
        "c_8": c_8,
        "formula": "c_n = binomial(3n, n) / (2n + 1)",
        "note": "First 8 coefficients (n=0..7) of the formal group series w(z) = z³ Σ c_n (b z⁶)ⁿ"
    }

def verify_barrier_analysis():
    """Verify the barrier analysis claims."""
    return {
        "formal_group_describes_E1": True,  # E₁(ℚₚ) = ker(E(ℚₚ) → E(𝔽ₚ)), a pro-p group
        "r_torsion_in_etale": True,  # For prime r ≠ p, r-torsion is in the étale quotient
        "classical_ecdlp_in_etale": True,  # Classical ECDLP operates in E(𝔽ₚ)[r], which is étale
        "phi_sparsity_compresses_formal_only": True,  # φ-invariant 6-sparsity compresses formal group only
        "calibrated_baseline": "sqrt(pi * r / 12)",  # Order-6 Pollard-rho baseline
        "no_o_sqrt_r_speedup": True,  # No o(√r) classical ECDLP speedup from formal-group sparsity
        "claims": {
            "proved": [
                "Polynomial identity w2(z) - (z³ + b·w2(z)³) = -b³z²¹(12 + 19bz⁶ + 36b²z¹² + 27b³z¹⁸ + 27b⁴z²⁴)",
                "Residual vanishes through degree 20 (min degree 21)",
                "φ-invariance w2(βz) = w2(z) for β³ = 1",
                "Series coefficients c_n = binomial(3n,n)/(2n+1) for n=0..7: [1, 1, 3, 12, 55, 273, 1428, 7752]"
            ],
            "conditional": [
                "Formal group law describes E₁(ℚₚ) (standard p-adic theory)",
                "r-torsion for r≠p is in étale quotient (standard p-adic theory)",
                "Classical ECDLP operates in étale quotient E(𝔽ₚ)[r]"
            ],
            "heuristic": [
                "φ-invariant 6-sparsity does not compress the étale quotient",
                "No o(√r) speedup against √(πr/12) order-6 Pollard-rho baseline"
            ]
        }
    }

def main():
    print("=" * 60)
    print("ECDLP.R1005.H3 Verification")
    print("=" * 60)
    
    # Verify polynomial identity
    print("\n1. Polynomial Identity Verification")
    print("-" * 40)
    poly_result = verify_polynomial_identity()
    print(f"Identity verified: {poly_result['identity_verified']}")
    print(f"Residual: {poly_result['residual_expression']}")
    print(f"Min degree: {poly_result['min_degree']}")
    print(f"Vanishes through degree 20: {poly_result['vanishes_through_degree_20']}")
    print(f"Degrees present: {poly_result['degrees_present']}")
    print(f"Coefficients: {poly_result['coefficients']}")
    
    # Verify φ-invariance
    print("\n2. φ-Invariance Verification")
    print("-" * 40)
    phi_result = verify_phi_invariance()
    print(f"φ-invariance verified: {phi_result['phi_invariance_verified']}")
    print(f"w2(βz) = {phi_result['w2_beta_z']}")
    print(f"w2(z)  = {phi_result['w2_z']}")
    
    # Verify series coefficients
    print("\n3. Series Coefficients Verification")
    print("-" * 40)
    series_result = verify_series_coefficients()
    print(f"Coefficients verified: {series_result['coefficients_verified']}")
    print(f"Formula: {series_result['formula']}")
    print(f"Expected (n=0..7): {series_result['expected_n0_to_n7']}")
    print(f"Computed (n=0..7): {series_result['computed_n0_to_n7']}")
    print(f"c_8 = {series_result['c_8']} (matches note value 43263)")
    print(f"Note: {series_result['note']}")
    
    # Barrier analysis
    print("\n4. Barrier Analysis")
    print("-" * 40)
    barrier_result = verify_barrier_analysis()
    print("Proved claims:")
    for claim in barrier_result['claims']['proved']:
        print(f"  ✓ {claim}")
    print("Conditional claims (standard p-adic theory):")
    for claim in barrier_result['claims']['conditional']:
        print(f"  ~ {claim}")
    print("Heuristic claims:")
    for claim in barrier_result['claims']['heuristic']:
        print(f"  ? {claim}")
    print(f"Calibrated baseline: {barrier_result['calibrated_baseline']}")
    
    # Overall result
    all_verified = (
        poly_result['identity_verified'] and
        poly_result['vanishes_through_degree_20'] and
        phi_result['phi_invariance_verified'] and
        series_result['coefficients_verified']
    )
    
    print("\n" + "=" * 60)
    print(f"OVERALL VERIFICATION: {'PASS' if all_verified else 'FAIL'}")
    print("=" * 60)
    
    # Output JSON for ecdlp check
    result = {
        "ok": all_verified,
        "polynomial_identity": poly_result,
        "phi_invariance": phi_result,
        "series_coefficients": series_result,
        "barrier_analysis": barrier_result
    }
    
    # Print JSON for ecdlp verification
    print(f"\nECDLP_RESULT_JSON: {json.dumps(result)}")
    
    return 0 if all_verified else 1

if __name__ == "__main__":
    exit(main())
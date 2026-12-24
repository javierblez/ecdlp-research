#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8450:
exact Y^4 conservation law for redundant-digit shell representations and
exact integer half-line indicator sign-cancellation identity.

Checks:
  1. For deterministic bases B in {2,3,4,5,7,10,16,101,1009}, depths
     g in {1,...,8}, and every m in {0,...,2g}, computes exact integer
     Y=B^g, N_f=B^(2m), W=B^(2g-m) and verifies N_f*W^2 == Y^4.
  2. For every integer pair (nu,k) in [-200,200]^2, with
     chi(nu,k) = 1_{nu>=0} - 1_{k<0},
     sgnHalf(n) = sign(n + 1/2) in {+1,-1},
     checks the exact rational identity
       chi(nu,k) = (1/2)*(sgnHalf(nu) + sgnHalf(k))
     and the exact integer identity
       2*chi(nu,k) = sgnHalf(nu) + sgnHalf(k).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite check
only; the Lean artifact proves the general theorems.
"""
import json
from fractions import Fraction

BASES = (2, 3, 4, 5, 7, 10, 16, 101, 1009)
MAX_G = 8
CHI_LO = -200
CHI_HI = 200


def sign_half(n):
    """Exact sign of n + 1/2 in {+1,-1} for integer n."""
    return 1 if 2 * n + 1 >= 0 else -1


def main():
    violations = 0
    y4_cases = 0
    y4_ok = 0
    for B in BASES:
        for g in range(1, MAX_G + 1):
            Y = B ** g
            for m in range(0, 2 * g + 1):
                Nf = B ** (2 * m)
                W = B ** (2 * g - m)
                y4_cases += 1
                if Nf * W * W == Y ** 4:
                    y4_ok += 1
                else:
                    violations += 1

    chi_cases = 0
    chi_rational_ok = 0
    chi_integer_ok = 0
    boundary_ok = 0
    boundary_cases = 0
    for nu in range(CHI_LO, CHI_HI + 1):
        sh_nu = sign_half(nu)
        ind_nu = 1 if nu >= 0 else 0
        for k in range(CHI_LO, CHI_HI + 1):
            sh_k = sign_half(k)
            chi = ind_nu - (1 if k < 0 else 0)
            chi_cases += 1
            rat_lhs = Fraction(chi, 1)
            rat_rhs = Fraction(sh_nu + sh_k, 2)
            if rat_lhs == rat_rhs:
                chi_rational_ok += 1
            else:
                violations += 1
            if 2 * chi == sh_nu + sh_k:
                chi_integer_ok += 1
            else:
                violations += 1
            if nu in (CHI_LO, -1, 0, 1, CHI_HI) and k in (
                CHI_LO, -1, 0, 1, CHI_HI
            ):
                boundary_cases += 1
                if rat_lhs == rat_rhs and 2 * chi == sh_nu + sh_k:
                    boundary_ok += 1
                else:
                    violations += 1

    out = {
        "task_id": "T-8450",
        "theorem_y4": "ECDLP.TateTheta.y4_conservation",
        "theorem_chi": "ECDLP.TateTheta.chi_half_line_sign",
        "y4_bases_tested": len(BASES),
        "y4_max_depth_g": MAX_G,
        "y4_cases_tested": y4_cases,
        "y4_identities_ok": y4_ok,
        "y4_all_ok": y4_ok == y4_cases,
        "chi_range_lo": CHI_LO,
        "chi_range_hi": CHI_HI,
        "chi_cases_tested": chi_cases,
        "chi_rational_identities_ok": chi_rational_ok,
        "chi_integer_2x_identities_ok": chi_integer_ok,
        "chi_boundary_cases_tested": boundary_cases,
        "chi_boundary_cases_ok": boundary_ok,
        "no_o_sqrt_n_general_ecdlp_claim": True,
        "violations": violations,
        "ok": violations == 0
        and y4_ok == y4_cases
        and chi_rational_ok == chi_cases
        and chi_integer_ok == chi_cases
        and boundary_ok == boundary_cases,
    }
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("T-8450 Y^4 conservation + half-line sign cancellation verifier.")
    print(
        f"Y^4 {y4_ok}/{y4_cases}; chi rational {chi_rational_ok}/{chi_cases}; "
        f"chi integer {chi_integer_ok}/{chi_cases}; boundary {boundary_ok}/{boundary_cases}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()

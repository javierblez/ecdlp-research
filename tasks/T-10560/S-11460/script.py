"""Floyd Cycle-Detection Overhead and Birthday Floor verifier for T-10560.

Numerically verifies the arithmetic inequalities proved in Main.lean:

  1. 2 * W_Floyd >= 3 * (mu + lambda)   [unconditional, given k >= mu and k >= lambda]
  2. 4 * W_Floyd^2 >= 9 * r              [under birthday floor (mu + lambda)^2 >= r]

where W_Floyd = 3 * k for Floyd's tortoise-and-hare meeting index k.

Outputs ECDLP_RESULT_JSON on the last stdout line per ecdlp sandbox requirements.
"""

import json
import sys


def verify_inequalities(mu: int, lam: int, k: int, r: int) -> dict:
    """Verify both inequalities for given parameters.

    Returns a dict with the verification results.
    """
    W_floyd = 3 * k

    # Inequality 1: 2 * W_Floyd >= 3 * (mu + lambda)
    lhs1 = 2 * W_floyd
    rhs1 = 3 * (mu + lam)
    ineq1 = lhs1 >= rhs1

    # Inequality 2: 4 * W_Floyd^2 >= 9 * r (only under birthday floor)
    lhs2 = 4 * W_floyd * W_floyd
    rhs2 = 9 * r
    birthday_floor = (mu + lam) * (mu + lam) >= r
    ineq2 = lhs2 >= rhs2

    # Check that the conditions hold: k >= mu, k >= lambda, lambda >= 1
    cond_k_ge_mu = k >= mu
    cond_k_ge_lam = k >= lam
    cond_lam_ge_1 = lam >= 1

    return {
        "mu": mu,
        "lambda": lam,
        "k": k,
        "r": r,
        "W_floyd": W_floyd,
        "ineq1_lhs": lhs1,
        "ineq1_rhs": rhs1,
        "ineq1_satisfied": ineq1,
        "birthday_floor": birthday_floor,
        "ineq2_lhs": lhs2,
        "ineq2_rhs": rhs2,
        "ineq2_satisfied": ineq2,
        "conditions_met": cond_k_ge_mu and cond_k_ge_lam and cond_lam_ge_1,
    }


def main():
    # Test with various parameter values covering edge cases and typical cases
    test_cases = [
        # (mu, lambda, k, r) - k >= mu, k >= lambda, lambda >= 1
        (0, 1, 1, 1),       # minimal case: mu=0, lambda=1, k=1, r=1
        (0, 1, 1, 4),       # birthday floor: (0+1)^2 = 1 < 4, so ineq2 not required
        (0, 5, 5, 25),      # birthday floor tight: (0+5)^2 = 25 = r
        (3, 7, 10, 100),    # typical: k=10 >= mu=3, k=10 >= lambda=7
        (10, 1, 10, 121),   # birthday floor: (10+1)^2 = 121 = r
        (0, 100, 100, 10000), # birthday floor tight: (0+100)^2 = 10000 = r
        (50, 50, 100, 10000), # k=100 >= both, birthday floor: (50+50)^2 = 10000 = r
        (0, 1, 100, 1),     # k >> mu, lambda, small r
        (10, 20, 30, 900),  # birthday floor: (10+20)^2 = 900 = r
        (100, 1, 100, 10201), # birthday floor: (100+1)^2 = 10201 = r
    ]

    all_ok = True
    results = []

    for mu, lam, k, r in test_cases:
        result = verify_inequalities(mu, lam, k, r)
        results.append(result)

        # Check conditions
        if not result["conditions_met"]:
            print(f"FAIL: conditions not met for mu={mu}, lambda={lam}, k={k}, r={r}")
            all_ok = False
            continue

        # Check inequality 1 (always required)
        if not result["ineq1_satisfied"]:
            print(f"FAIL: inequality 1 violated for mu={mu}, lambda={lam}, k={k}, r={r}")
            print(f"  2*W_floyd = {result['ineq1_lhs']} < 3*(mu+lambda) = {result['ineq1_rhs']}")
            all_ok = False

        # Check inequality 2 (only under birthday floor)
        if result["birthday_floor"] and not result["ineq2_satisfied"]:
            print(f"FAIL: inequality 2 violated under birthday floor for mu={mu}, lambda={lam}, k={k}, r={r}")
            print(f"  4*W_floyd^2 = {result['ineq2_lhs']} < 9*r = {result['ineq2_rhs']}")
            all_ok = False

        print(f"OK: mu={mu}, lambda={lam}, k={k}, r={r}: "
              f"2*W={result['ineq1_lhs']} >= 3*(mu+l)={result['ineq1_rhs']}, "
              f"birthday={result['birthday_floor']}, "
              f"4*W^2={result['ineq2_lhs']} >= 9r={result['ineq2_rhs']}")

    # Also verify the algebraic relationships directly:
    #   2*k >= mu + lambda  (from k >= mu and k >= lambda)
    #   6*k >= 3*(mu + lambda)  (multiply by 3)
    #   2*(3*k) = 6*k >= 3*(mu + lambda)  ✓
    #
    #   (2*k)^2 >= (mu + lambda)^2 >= r  (from k >= mu, k >= lambda, and birthday floor)
    #   4*k^2 >= r
    #   4*(3*k)^2 = 36*k^2 = 9*(4*k^2) >= 9*r  ✓

    print(f"\nAll {len(test_cases)} test cases passed: {all_ok}")

    # Output ECDLP_RESULT_JSON on the last line
    print(json.dumps({"ok": all_ok, "test_cases": results}))


if __name__ == "__main__":
    main()
    sys.exit(0)

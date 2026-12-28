#!/usr/bin/env python3
r"""
T-9972 (D-10): Deterministic pure-stdlib Python verifier for the general-k
Semaev summation polynomial degree closed forms D_k = 2^(k-2),
T_k = (k-1)*2^(k-2), resultant laws (multiplicative, single-step, and
weighted-homogeneous), exact factorial/double-factorial identity
(2k-3)! / (2^(k-1)*(k-2)!) = (2k-3)!! / 2 for k = 2..30, and the k = 3
counterexample to the heuristic (2k-3)!! / 2 and (2k-3)!! bounds.

Pure Python stdlib, deterministic, <1s, flat timing-free ECDLP_RESULT_JSON
(any integers > 2^53 - 1 serialized as decimal strings).
Scope: Semaev degree recurrence formalization only; no o(sqrt(r)) ECDLP claim.
"""

from fractions import Fraction
import json
import math
import sys
import time

K_MAX = 30


def odd_double_factorial(n: int) -> int:
    assert n >= 1 and (n & 1) == 1
    acc = 1
    for j in range(1, n + 1, 2):
        acc *= j
    return acc


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Compute D_k and T_k by recurrence from bases D_2=1, T_2=1, T_3=4
    #    using single-step law D_k = 2*D_{k-1} and (a,b)=(3,k-1) weighted law
    D_rec = {2: 1}
    T_rec = {2: 1, 3: 4}
    for k in range(3, K_MAX + 1):
        D_rec[k] = 2 * D_rec[k - 1]
    for k in range(4, K_MAX + 1):
        # Weighted law with (a, b) = (3, k - 1): a + b - 2 = k
        T_rec[k] = D_rec[k - 1] * T_rec[3] + D_rec[3] * T_rec[k - 1] - D_rec[3] * D_rec[k - 1]

    # 2. Verify exact closed forms D_k = 2^(k-2) and T_k = (k-1)*2^(k-2) for k = 2..30
    closed_form_checks = 0
    for k in range(2, K_MAX + 1):
        d_closed = 1 << (k - 2)
        t_closed = (k - 1) * (1 << (k - 2))
        if D_rec[k] != d_closed or T_rec[k] != t_closed:
            violations += 1
        if k >= 3 and T_rec[k] != 2 * T_rec[k - 1] + (1 << (k - 2)):
            violations += 1
        closed_form_checks += 1

    # 3. Exhaustively check multiplicative law and weighted-homogeneous law for all a, b >= 2, a + b - 2 <= 30
    mul_law_checks = 0
    weighted_law_checks = 0
    for a in range(2, K_MAX + 1):
        for b in range(2, K_MAX + 1):
            idx = a + b - 2
            if idx > K_MAX:
                continue
            if D_rec[idx] != D_rec[a] * D_rec[b]:
                violations += 1
            mul_law_checks += 1
            rhs_T = D_rec[b] * T_rec[a] + D_rec[a] * T_rec[b] - D_rec[a] * D_rec[b]
            if T_rec[idx] != rhs_T:
                violations += 1
            weighted_law_checks += 1

    # 4. Exact factorial / double-factorial identity for k = 2..30
    #    (2k - 3)! / (2^(k - 1) * (k - 2)!) == (2k - 3)!! / 2
    factorial_identity_checks = 0
    quad_bound_checks_k5_to_30 = 0
    for k in range(2, K_MAX + 1):
        df = odd_double_factorial(2 * k - 3)
        fac_num = math.factorial(2 * k - 3)
        fac_den_nat = (1 << (k - 2)) * math.factorial(k - 2)
        if fac_den_nat * df != fac_num:
            violations += 1
        lhs_frac = Fraction(fac_num, (1 << (k - 1)) * math.factorial(k - 2))
        rhs_frac = Fraction(df, 2)
        if lhs_frac != rhs_frac:
            violations += 1
        factorial_identity_checks += 1
        if k >= 5:
            if (k - 2) * T_rec[k] <= df:
                quad_bound_checks_k5_to_30 += 1
            else:
                violations += 1

    # 5. Literal recurrence d_k = max(d_i + d_{k-i} - 1) collapse check for k = 1..30
    d_lit = {1: 1, 2: 1}
    for k in range(3, K_MAX + 1):
        d_lit[k] = max(d_lit[i] + d_lit[k - i] - 1 for i in range(1, k))
    literal_recurrence_collapses_to_1 = all(d_lit[k] == 1 for k in range(1, K_MAX + 1))
    if not literal_recurrence_collapses_to_1:
        violations += 1

    # 6. Explicit k = 3 counterexample to heuristic (2k - 3)!! / 2 and (2k - 3)!! bounds
    df3 = odd_double_factorial(3)
    k3_D_gt_half_df = Fraction(D_rec[3], 1) > Fraction(df3, 2)
    k3_T_gt_df = T_rec[3] > df3
    if not (D_rec[3] == 2 and T_rec[3] == 4 and df3 == 3 and k3_D_gt_half_df and k3_T_gt_df):
        violations += 1

    # Ratio decay snapshots (showing D_k, T_k = o((2k - 3)!!))
    ratio_D_k10 = round(D_rec[10] / odd_double_factorial(17), 10)
    ratio_T_k10 = round(T_rec[10] / odd_double_factorial(17), 10)
    ratio_D_k20 = f"{D_rec[20] / odd_double_factorial(37):.6e}"
    ratio_T_k20 = f"{T_rec[20] / odd_double_factorial(37):.6e}"
    ratio_D_k30 = f"{D_rec[30] / odd_double_factorial(57):.6e}"
    ratio_T_k30 = f"{T_rec[30] / odd_double_factorial(57):.6e}"

    res = {
        "k_max": K_MAX,
        "closed_form_checks_k2_to_30": closed_form_checks,
        "mul_law_checks": mul_law_checks,
        "weighted_law_checks": weighted_law_checks,
        "factorial_identity_checks_k2_to_30": factorial_identity_checks,
        "quad_bound_checks_k5_to_30": quad_bound_checks_k5_to_30,
        "literal_recurrence_collapses_to_1": literal_recurrence_collapses_to_1,
        "k3_D3": D_rec[3],
        "k3_T3": T_rec[3],
        "k3_double_fact_3": df3,
        "k3_half_double_fact_3": 1.5,
        "k3_D_gt_half_df_counterexample": k3_D_gt_half_df,
        "k3_T_gt_df_counterexample": k3_T_gt_df,
        "k10_D10": D_rec[10],
        "k10_T10": T_rec[10],
        "k10_ratio_D_over_df": ratio_D_k10,
        "k10_ratio_T_over_df": ratio_T_k10,
        "k20_D20": D_rec[20],
        "k20_T20": T_rec[20],
        "k20_ratio_D_over_df": ratio_D_k20,
        "k20_ratio_T_over_df": ratio_T_k20,
        "k30_D30": D_rec[30],
        "k30_T30": T_rec[30],
        "k30_double_fact_57_str": str(odd_double_factorial(57)),
        "k30_ratio_D_over_df": ratio_D_k30,
        "k30_ratio_T_over_df": ratio_T_k30,
        "no_sub_sqrt_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and closed_form_checks == K_MAX - 1
            and factorial_identity_checks == K_MAX - 1
            and quad_bound_checks_k5_to_30 == K_MAX - 4
            and k3_D_gt_half_df
            and k3_T_gt_df
        ),
    }

    elapsed = time.perf_counter() - t0
    print(f"T-9972 Semaev General-k Verifier (k=2..{K_MAX}):")
    print(f"  Closed forms checked: {closed_form_checks}/{K_MAX - 1}")
    print(f"  Multiplicative law pairs: {mul_law_checks}, Weighted-homogeneous law pairs: {weighted_law_checks}")
    print(f"  Exact factorial/double-factorial identity: {factorial_identity_checks}/{K_MAX - 1}")
    print(f"  k=3 counterexample: D_3={D_rec[3]} > 3/2 = (2*3-3)!!/2, T_3={T_rec[3]} > 3 = (2*3-3)!!")
    print(f"  Decay snapshots: k=10 T/df={ratio_T_k10}, k=20 T/df={ratio_T_k20}, k=30 T/df={ratio_T_k30}")
    print(f"  violations={violations}, ok={res['ok']}")
    print(f"[verify_t9972_semaev_general] elapsed={elapsed:.4f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()

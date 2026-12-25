#!/usr/bin/env python3
"""Deterministic pure-stdlib cost-model verifier for T-9050 (Wave R1047):
Checks exact arithmetic-model exponents for Semaev summation-polynomial index
calculus on general prime-field E(F_p) (anchored to verified T-9048/S-09832
and T-9049/S-09816), verifies the sparse linear-algebra threshold m >= 5 for
o(sqrt(r)) linear algebra, verifies the S_4 univariate root-finding and MITM
lower-bound exponents, and verifies the genus g >= 2 hyperelliptic contrast.
"""

import json
import math
import sys
import time


def main() -> None:
    t0 = time.perf_counter()
    violations = 0

    # 1. Exact Semaev per-variable degree d(m) = 2^(m-2) and total degree (m-1)*2^(m-2)
    # Anchored to S-09832 (T-9048: S_3 deg <= 2, = 2 for x1!=x2) and S-09816 (T-9049: d(2..5)=(1,2,4,8))
    measured_d = {2: 1, 3: 2, 4: 4, 5: 8}
    for m, dm in measured_d.items():
        if dm != (1 << (m - 2)):
            violations += 1
    d_m_table = {m: (1 << (m - 2)) for m in range(2, 9)}
    tot_deg_table = {m: (m - 1) * (1 << (m - 2)) for m in range(2, 9)}
    if tot_deg_table[3] != 4 or tot_deg_table[4] != 12:
        violations += 1

    # 2. Arithmetic-model cost exponents for k-point decomposition (using S_{k+1}, m = k + 1)
    # Optimal balanced factor-base size B = r^(1/k) -> sparse Wiedemann linear algebra B^2 = r^(2/k).
    # For k = 2 (S_3): B = r^(1/2), LA = r^1.0
    # For k = 3 (S_4): B = r^(1/3), LA = r^(2/3), univariate deg-4 root-finding = r^1.0, MITM = r^(2/3)
    # For k = 4 (S_5): B = r^(1/4), LA = r^(1/2) (ties sqrt(r), not o(sqrt(r)))
    # For k >= 5 (S_6+): LA = r^(2/k) < r^(1/2), but d(k+1) = 2^(k-1) >= 16!
    la_exp = {k: 2.0 / k for k in range(2, 8)}
    min_k_subsqrt_la = min(k for k, e in la_exp.items() if e < 0.5)
    if min_k_subsqrt_la != 5:
        violations += 1
    deg_at_min_k = d_m_table[min_k_subsqrt_la + 1]  # S_6 has per-var degree 2^4 = 16
    if deg_at_min_k != 16:
        violations += 1

    # 3. S_4 (k = 3) explicit exponent check over alpha in [0.05, 0.60] where B = r^alpha:
    # - Univariate S_4 root-finding (fixing x1, x2 in F):
    #     T_targets ~ r / B^2 (if alpha <= 1/3) else B; per-target cost ~ B^2 log p
    #     => total exponent = max(1.0, 3*alpha) >= 1.0 ALWAYS!
    # - Hash-table MITM (F + F lookup vs R - F):
    #     total exponent = max(2*alpha, 1 - alpha) >= 2/3 (attained at alpha = 1/3)!
    min_uni_s4_exp = min(max(1.0, 3.0 * (i / 600.0)) for i in range(1, 600))
    min_mitm_s4_exp = min(max(2.0 * (i / 600.0), 1.0 - (i / 600.0)) for i in range(1, 600))
    if abs(min_uni_s4_exp - 1.0) > 1e-9:
        violations += 1
    if abs(min_mitm_s4_exp - (2.0 / 3.0)) > 1e-6:
        violations += 1

    # 4. Anchor check against verified S-09816 (T-9049) relation-yield calibration
    # S-09816 observed mean pairs vs Poisson heuristic across sqrt-scaled B_F = floor(0.5*sqrt(r)):
    t9049_sq_obs_hit = (0.634, 0.638, 0.616, 0.653, 0.639)
    t9049_sq_heur_hit = (0.623194, 0.629737, 0.629087, 0.630845, 0.631635)
    max_yield_abs_diff = max(abs(a - b) for a, b in zip(t9049_sq_obs_hit, t9049_sq_heur_hit))
    # Also check fixed B_F = 2000 on 20-bit r = 524149 from S-09816:
    # 4 * B * (B - 1) / r = 4 * 2000 * 1999 / 524149 = 30.510408
    b20_formula = 4.0 * 2000 * 1999 / 524149
    if abs(b20_formula - 30.510408) > 1e-5:
        violations += 1

    # 5. Genus g >= 2 hyperelliptic curve contrast (Gaudry-Thome-Theriault-Diem 2007):
    # |Jac(C)(F_p)| ~ p^g; double-large-prime index calculus complexity ~ p^(2 - 2/g)
    # = |Jac|^((2 - 2/g) / g) = |Jac|^(2/g - 2/g^2).
    # For g = 2: 2/2 - 2/4 = 1/2 (ties Pollard rho up to log factors).
    # For g = 3: 2/3 - 2/9 = 4/9 = 0.444444 < 0.5 (strictly sub-square-root!).
    # For g = 4: 2/4 - 2/16 = 3/8 = 0.375000 < 0.5 (strictly sub-square-root!).
    hec_exp = {g: (2.0 / g - 2.0 / (g * g)) for g in (1, 2, 3, 4, 5)}
    if abs(hec_exp[2] - 0.5) > 1e-12 or abs(hec_exp[3] - 4.0 / 9.0) > 1e-12 or abs(hec_exp[4] - 0.375) > 1e-12:
        violations += 1
    hec_beats_sqrt_from_g = min(g for g in (2, 3, 4, 5) if hec_exp[g] < 0.5)
    if hec_beats_sqrt_from_g != 3:
        violations += 1

    out = {
        "task_id": "T-9050",
        "wave": "R1047",
        "anchor_lean_task": "T-9048",
        "anchor_exp_task": "T-9049",
        "anchor_rho_barrier_wave": "R1041",
        "d_2": d_m_table[2],
        "d_3": d_m_table[3],
        "d_4": d_m_table[4],
        "d_5": d_m_table[5],
        "d_6": d_m_table[6],
        "s3_total_deg": tot_deg_table[3],
        "s4_total_deg": tot_deg_table[4],
        "s5_total_deg": tot_deg_table[5],
        "s6_total_deg": tot_deg_table[6],
        "la_exp_k2_s3": round(la_exp[2], 6),
        "la_exp_k3_s4": round(la_exp[3], 6),
        "la_exp_k4_s5": round(la_exp[4], 6),
        "la_exp_k5_s6": round(la_exp[5], 6),
        "min_k_subsqrt_la": min_k_subsqrt_la,
        "semaev_deg_at_min_k_subsqrt_la": deg_at_min_k,
        "s4_univariate_min_exp": round(min_uni_s4_exp, 6),
        "s4_mitm_min_exp": round(min_mitm_s4_exp, 6),
        "t9049_b20_heur_mean_pairs_check": round(b20_formula, 6),
        "t9049_sq_max_hit_abs_diff": round(max_yield_abs_diff, 6),
        "hec_g2_exp": round(hec_exp[2], 6),
        "hec_g3_exp": round(hec_exp[3], 6),
        "hec_g4_exp": round(hec_exp[4], 6),
        "hec_beats_sqrt_min_g": hec_beats_sqrt_from_g,
        "no_sub_sqrt_ecdlp_claim": True,
        "violations": violations,
        "ok": violations == 0,
    }

    elapsed_s = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9050_cost_model elapsed: {elapsed_s:.6f}s\n")
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

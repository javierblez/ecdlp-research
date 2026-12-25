#!/usr/bin/env python3
"""
Falsifiable verification for T-8388:
Tests whether a Teske 16-adding Pollard's rho walk on E/F_p: y^2 = x^3 + 7
(p = 1000003, prime order r = 999007) with distinguished-point mask
x = 0 (mod 2^b) satisfies:
  - empirical mean tail length D_bar_b / 2^b in [0.80, 1.25],
  - coefficient of variation sigma_b / D_bar_b in [0.80, 1.25],
  - 0 / 600 walks entering a short cycle of length < 2^(b + 3) before hitting a DP,
across 200 seeded walks for each b in {4, 6, 8} (step cap 2^(b + 4)).

Also computes the exact discrete random-mapping theoretical law on r = 999007
and runs a 5-table independent ensemble (3,000 walks total) to separate
finite-sample noise from systematic finite-group fruitless-cycle effects.

Pure Python stdlib only; deterministic seeds; all parameters inline.
"""

import hashlib
import json
import math
import random
import sys
import time


P = 1000003
B_CURVE = 7
R_ORDER = 999007
G = (2, 579196)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B_CURVE)) % P == 0


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_mul_unreduced(k, pt):
    """Unreduced binary double-and-add (NO k %= R_ORDER)."""
    R = None
    Q = pt
    while k > 0:
        if k & 1:
            R = aff_add(R, Q)
        Q = aff_add(Q, Q)
        k >>= 1
    return R


def sha256_partition_16(x):
    """Cryptographic 16-way partition independent of low bits x mod 2^b."""
    return hashlib.sha256(x.to_bytes(4, "big")).digest()[0] & 15


def random_mapping_theory(r, b):
    """Exact discrete random-mapping law for DP density theta = 2^-b on size r."""
    theta = 1.0 / (1 << b)
    surv_no_rep = 1.0
    surv_no_dp = 1.0
    p_hit = 0.0
    p_cyc = 0.0
    m1 = 0.0
    m2 = 0.0
    for t in range(1, 25000):
        p_rep = surv_no_dp * surv_no_rep * (t / r)
        p_cyc += p_rep
        surv_no_rep *= (1.0 - t / r)
        p_dp = surv_no_dp * surv_no_rep * theta
        p_hit += p_dp
        m1 += t * p_dp
        m2 += t * t * p_dp
        surv_no_dp *= (1.0 - theta)
        if surv_no_dp * surv_no_rep < 1e-15:
            break
    cond_mean = m1 / p_hit
    cond_var = m2 / p_hit - cond_mean * cond_mean
    cond_cv = math.sqrt(cond_var) / cond_mean
    return {
        "p_fruitless_cycle": p_cyc,
        "expected_cycles_per_200": 200.0 * p_cyc,
        "prob_zero_in_200": (1.0 - p_cyc) ** 200,
        "cond_mean_ratio": cond_mean / (1 << b),
        "cond_cv": cond_cv,
    }


def run_teske16_trial(seed, walks_per_b=200, check_integrity_stride=1):
    """Run 16-adding Teske walk experiment for b in {4, 6, 8}."""
    rng = random.Random(seed)
    secret = rng.randrange(2, R_ORDER - 1)
    Q = aff_mul_unreduced(secret, G)

    # 16-adding Teske table M_j = [a_j]G + [b_j]Q
    M = []
    for _ in range(16):
        aj = rng.randrange(1, R_ORDER)
        bj = rng.randrange(1, R_ORDER)
        Mj = aff_add(aff_mul_unreduced(aj, G), aff_mul_unreduced(bj, Q))
        assert Mj is not None and on_curve(Mj)
        M.append((aj, bj, Mj))

    per_b = {}
    integrity_checked = 0
    integrity_passed = 0

    for b in (4, 6, 8):
        mask = (1 << b) - 1
        cap = 1 << (b + 4)
        short_thresh = 1 << (b + 3)

        tails = []
        trapped_cycles = []
        short_cycles = 0
        capped_no_cycle = 0
        infinity_hits = 0

        for w in range(walks_per_b):
            u = rng.randrange(1, R_ORDER)
            v = rng.randrange(1, R_ORDER)
            R = aff_add(aff_mul_unreduced(u, G), aff_mul_unreduced(v, Q))
            seen = {R: 0}
            finished = False

            for st in range(1, cap + 1):
                if R is None:
                    infinity_hits += 1
                    finished = True
                    break
                idx = sha256_partition_16(R[0])
                aj, bj, Mj = M[idx]
                R = aff_add(R, Mj)
                u = (u + aj) % R_ORDER
                v = (v + bj) % R_ORDER

                if R is None:
                    infinity_hits += 1
                    finished = True
                    break

                if (R[0] & mask) == 0:
                    tails.append(st)
                    if w % check_integrity_stride == 0:
                        integrity_checked += 1
                        R_chk = aff_mul_unreduced((u + v * secret) % R_ORDER, G)
                        if R_chk == R:
                            integrity_passed += 1
                    finished = True
                    break

                if R in seen:
                    cyc_len = st - seen[R]
                    trapped_cycles.append(cyc_len)
                    if cyc_len < short_thresh:
                        short_cycles += 1
                    if w % check_integrity_stride == 0:
                        integrity_checked += 1
                        R_chk = aff_mul_unreduced((u + v * secret) % R_ORDER, G)
                        if R_chk == R:
                            integrity_passed += 1
                    finished = True
                    break

                seen[R] = st

            if not finished:
                capped_no_cycle += 1

        mean_d = sum(tails) / len(tails)
        var_d = sum((x - mean_d) ** 2 for x in tails) / (len(tails) - 1)
        sd_d = math.sqrt(var_d)
        mean_ratio = mean_d / (1 << b)
        cv = sd_d / mean_d
        bounds_ok = (0.80 <= mean_ratio <= 1.25) and (0.80 <= cv <= 1.25)

        per_b[b] = {
            "dp_hits": len(tails),
            "mean_d": round(mean_d, 4),
            "mean_ratio": round(mean_ratio, 4),
            "cv": round(cv, 4),
            "bounds_ok": bounds_ok,
            "trapped_cycles": len(trapped_cycles),
            "short_cycles_lt_2bp3": short_cycles,
            "min_cycle_len": min(trapped_cycles) if trapped_cycles else 0,
            "max_cycle_len": max(trapped_cycles) if trapped_cycles else 0,
            "capped_no_cycle": capped_no_cycle,
            "infinity_hits": infinity_hits,
        }

    total_short = sum(per_b[b]["short_cycles_lt_2bp3"] for b in (4, 6, 8))
    all_bounds_ok = all(per_b[b]["bounds_ok"] for b in (4, 6, 8))
    hypothesis_satisfied = all_bounds_ok and (total_short == 0)
    return {
        "per_b": per_b,
        "total_short_cycles": total_short,
        "all_bounds_ok": all_bounds_ok,
        "hypothesis_satisfied": hypothesis_satisfied,
        "integrity_checked": integrity_checked,
        "integrity_passed": integrity_passed,
    }


def main():
    t0 = time.perf_counter()

    # 1. Curve & subgroup certification (unreduced [r]G = O and [r-1]G = -G)
    assert is_prime(P) and is_prime(R_ORDER)
    assert on_curve(G)
    rG = aff_mul_unreduced(R_ORDER, G)
    rm1G = aff_mul_unreduced(R_ORDER - 1, G)
    curve_certified = (rG is None) and (rm1G == (G[0], (-G[1]) % P))
    assert curve_certified

    # 2. Exact random-mapping theoretical baselines for r = 999007
    th = {b: random_mapping_theory(R_ORDER, b) for b in (4, 6, 8)}

    # 3. Primary single-table experiment (exact method: 200 walks x 3 widths = 600 walks)
    primary = run_teske16_trial(seed=8388, walks_per_b=200, check_integrity_stride=1)

    # 4. 5-table independent ensemble (5 x 600 = 3,000 walks) to measure systematic rates
    ens_seeds = (838801, 838802, 838803, 838804, 838805)
    ens_runs = [run_teske16_trial(s, walks_per_b=200, check_integrity_stride=20) for s in ens_seeds]

    ens_short_b = {
        b: sum(r["per_b"][b]["short_cycles_lt_2bp3"] for r in ens_runs) for b in (4, 6, 8)
    }
    ens_mean_ratio_b = {
        b: round(sum(r["per_b"][b]["mean_ratio"] for r in ens_runs) / len(ens_runs), 4)
        for b in (4, 6, 8)
    }
    ens_cv_b = {
        b: round(sum(r["per_b"][b]["cv"] for r in ens_runs) / len(ens_runs), 4)
        for b in (4, 6, 8)
    }
    ens_tables_with_short_cycle = sum(1 for r in ens_runs if r["total_short_cycles"] > 0)
    ens_tables_satisfying_full_hyp = sum(1 for r in ens_runs if r["hypothesis_satisfied"])
    ens_integrity_ok = all(r["integrity_checked"] == r["integrity_passed"] for r in ens_runs)

    elapsed = time.perf_counter() - t0

    # Verdict: hypothesis claims 0/600 short cycles AND [0.80, 1.25] bounds for all b in {4,6,8}.
    # Refuted if primary fails AND systematic fruitless-cycle rate at b=8 falsifies 0/600.
    refuted = (
        curve_certified
        and primary["integrity_passed"] == primary["integrity_checked"]
        and ens_integrity_ok
        and (not primary["hypothesis_satisfied"])
        and ens_tables_with_short_cycle == len(ens_seeds)
        and ens_short_b[8] > 0
    )

    out = {
        "task": "T-8388",
        "p": P,
        "curve_b": B_CURVE,
        "group_order_r": R_ORDER,
        "curve_certified_unreduced": curve_certified,
        "primary_seed": 8388,
        "primary_integrity_checked": primary["integrity_checked"],
        "primary_integrity_passed": primary["integrity_passed"],
        "primary_b4_dp_hits": primary["per_b"][4]["dp_hits"],
        "primary_b4_mean_ratio": primary["per_b"][4]["mean_ratio"],
        "primary_b4_cv": primary["per_b"][4]["cv"],
        "primary_b4_short_cycles": primary["per_b"][4]["short_cycles_lt_2bp3"],
        "primary_b6_dp_hits": primary["per_b"][6]["dp_hits"],
        "primary_b6_mean_ratio": primary["per_b"][6]["mean_ratio"],
        "primary_b6_cv": primary["per_b"][6]["cv"],
        "primary_b6_short_cycles": primary["per_b"][6]["short_cycles_lt_2bp3"],
        "primary_b8_dp_hits": primary["per_b"][8]["dp_hits"],
        "primary_b8_mean_ratio": primary["per_b"][8]["mean_ratio"],
        "primary_b8_cv": primary["per_b"][8]["cv"],
        "primary_b8_short_cycles": primary["per_b"][8]["short_cycles_lt_2bp3"],
        "primary_b8_min_cycle_len": primary["per_b"][8]["min_cycle_len"],
        "primary_total_short_cycles": primary["total_short_cycles"],
        "primary_all_bounds_ok": primary["all_bounds_ok"],
        "primary_hypothesis_satisfied": primary["hypothesis_satisfied"],
        "theory_b4_p_cycle": round(th[4]["p_fruitless_cycle"], 6),
        "theory_b6_p_cycle": round(th[6]["p_fruitless_cycle"], 6),
        "theory_b8_p_cycle": round(th[8]["p_fruitless_cycle"], 6),
        "theory_b8_expected_cycles_per_200": round(th[8]["expected_cycles_per_200"], 2),
        "theory_b8_cond_mean_ratio": round(th[8]["cond_mean_ratio"], 4),
        "theory_b8_cond_cv": round(th[8]["cond_cv"], 4),
        "ensemble_tables": len(ens_seeds),
        "ensemble_walks_per_b": 200 * len(ens_seeds),
        "ensemble_b4_mean_ratio": ens_mean_ratio_b[4],
        "ensemble_b4_cv": ens_cv_b[4],
        "ensemble_b4_short_cycles": ens_short_b[4],
        "ensemble_b6_mean_ratio": ens_mean_ratio_b[6],
        "ensemble_b6_cv": ens_cv_b[6],
        "ensemble_b6_short_cycles": ens_short_b[6],
        "ensemble_b8_mean_ratio": ens_mean_ratio_b[8],
        "ensemble_b8_cv": ens_cv_b[8],
        "ensemble_b8_short_cycles": ens_short_b[8],
        "ensemble_tables_with_short_cycles": ens_tables_with_short_cycle,
        "ensemble_tables_satisfying_full_hyp": ens_tables_satisfying_full_hyp,
        "hypothesis_refuted": refuted,
    }

    print(f"Completed T-8388 verification in {elapsed:.2f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if not refuted:
        sys.exit(1)


if __name__ == "__main__":
    main()

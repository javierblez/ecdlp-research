#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8535:
Sato-Tate semicircle trace distribution for ordinary non-CM E: y^2 = x^3 + x + 1
vs. 50% supersingular Dirac spike for j = 0 CM curve E_7: y^2 = x^3 + 7
across the first 500 primes p >= 1009 (and 400-prime prefix).
"""

import json
import math


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def first_primes_ge(start: int, count: int):
    primes = []
    cand = start if start % 2 == 1 else start + 1
    while len(primes) < count:
        if is_prime(cand):
            primes.append(cand)
        cand += 2
    return primes


def build_legendre_table(p: int):
    """Exact Legendre symbol table leg[r] in {-1, 0, 1} for 0 <= r < p in O(p)."""
    leg = [-1] * p
    leg[0] = 0
    for i in range(1, (p + 1) // 2):
        leg[(i * i) % p] = 1
    return leg


def exact_trace(p: int, a: int, b: int, leg) -> int:
    """Exact Frobenius trace t_p = -sum_{x=0}^{p-1} Legendre(x^3 + a*x + b, p)."""
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        s += leg[rhs]
    return -s


def direct_point_count_trace(p: int, a: int, b: int) -> int:
    """Independent point-count cross-check using Euler criterion pow(rhs, (p-1)//2, p)."""
    pts = 1  # point at infinity
    half = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pts += 1
        elif pow(rhs, half, p) == 1:
            pts += 2
    return p + 1 - pts


def sato_tate_cdf(x: float) -> float:
    if x <= -1.0:
        return 0.0
    if x >= 1.0:
        return 1.0
    return 0.5 + (x * math.sqrt(1.0 - x * x) + math.asin(x)) / math.pi


def ks_distance_to_sato_tate(xs) -> float:
    """Exact two-sided Kolmogorov-Smirnov statistic sup_x |F_n(x) - F_ST(x)|."""
    s = sorted(xs)
    n = len(s)
    d_max = 0.0
    for i, val in enumerate(s):
        f_st = sato_tate_cdf(val)
        d_lo = abs(i / n - f_st)
        d_hi = abs((i + 1) / n - f_st)
        if d_lo > d_max:
            d_max = d_lo
        if d_hi > d_max:
            d_max = d_hi
    return d_max


def compute_stats(primes, traces):
    n = len(primes)
    xs = [t / (2.0 * math.sqrt(p)) for p, t in zip(primes, traces)]
    m1 = sum(xs) / n
    m2 = sum(x * x for x in xs) / n
    m4 = sum(x ** 4 for x in xs) / n
    ss_count = sum(1 for t in traces if t == 0)
    p2mod3 = [(p, t) for p, t in zip(primes, traces) if p % 3 == 2]
    p1mod3 = [(p, t) for p, t in zip(primes, traces) if p % 3 == 1]
    ss_p2mod3 = sum(1 for _, t in p2mod3 if t == 0)
    ss_p1mod3 = sum(1 for _, t in p1mod3 if t == 0)
    m2_p1mod3 = sum((t / (2.0 * math.sqrt(p))) ** 2 for p, t in p1mod3) / len(p1mod3)
    ks = ks_distance_to_sato_tate(xs)
    return {
        "n": n,
        "m1": m1,
        "m2": m2,
        "m4": m4,
        "ss_count": ss_count,
        "ss_frac": ss_count / n,
        "p2mod3_count": len(p2mod3),
        "p1mod3_count": len(p1mod3),
        "ss_p2mod3_count": ss_p2mod3,
        "ss_p2mod3_frac": ss_p2mod3 / len(p2mod3),
        "ss_p1mod3_count": ss_p1mod3,
        "m2_p1mod3": m2_p1mod3,
        "ks": ks,
    }


def main() -> None:
    violations = 0
    primes_500 = first_primes_ge(1009, 500)
    if primes_500[0] != 1009 or len(primes_500) != 500:
        violations += 1

    traces_noncm = []
    traces_cm = []
    hasse_ok = 0
    crosscheck_ok = 0

    for idx, p in enumerate(primes_500):
        # Good reduction checks: E_nonCM (disc -16*31), E_7 (disc -16*27*49)
        if (4 * 1 + 27 * 1) % p == 0 or (27 * 49) % p == 0:
            violations += 1
        leg = build_legendre_table(p)
        t_ncm = exact_trace(p, 1, 1, leg)
        t_cm = exact_trace(p, 0, 7, leg)

        bound = 2.0 * math.sqrt(p)
        if abs(t_ncm) <= bound and abs(t_cm) <= bound:
            hasse_ok += 1
        else:
            violations += 1

        if idx < 5:
            if t_ncm == direct_point_count_trace(p, 1, 1) and t_cm == direct_point_count_trace(p, 0, 7):
                crosscheck_ok += 1
            else:
                violations += 1

        traces_noncm.append(t_ncm)
        traces_cm.append(t_cm)

    st_ncm_500 = compute_stats(primes_500, traces_noncm)
    st_cm_500 = compute_stats(primes_500, traces_cm)
    st_ncm_400 = compute_stats(primes_500[:400], traces_noncm[:400])
    st_cm_400 = compute_stats(primes_500[:400], traces_cm[:400])

    # Hypothesis criteria checks
    noncm_m2_ok = abs(st_ncm_500["m2"] - 0.250) <= 0.04
    noncm_m4_ok = abs(st_ncm_500["m4"] - 0.125) <= 0.04
    noncm_ss_lt_5pct = st_ncm_500["ss_frac"] < 0.05
    cm_p2mod3_all_zero = (st_cm_500["ss_p2mod3_count"] == st_cm_500["p2mod3_count"])
    cm_p1mod3_zero_count = st_cm_500["ss_p1mod3_count"]
    cm_m2_near_025 = abs(st_cm_500["m2"] - 0.250) <= 0.04
    ks_separation_gt_5x = (st_cm_500["ks"] > 5.0 * st_ncm_500["ks"])

    hypothesis_supported = bool(
        noncm_m2_ok
        and noncm_m4_ok
        and noncm_ss_lt_5pct
        and cm_p2mod3_all_zero
        and cm_m2_near_025
        and ks_separation_gt_5x
    )

    result = {
        "task_id": "T-8535",
        "p_min": primes_500[0],
        "p_400th": primes_500[399],
        "p_500th": primes_500[499],
        "primes_count": 500,
        "hasse_checked": hasse_ok,
        "direct_crosscheck_passed": crosscheck_ok,
        "noncm_500_m1": round(st_ncm_500["m1"], 5),
        "noncm_500_m2": round(st_ncm_500["m2"], 5),
        "noncm_500_m4": round(st_ncm_500["m4"], 5),
        "noncm_500_ss_count": st_ncm_500["ss_count"],
        "noncm_500_ss_frac": round(st_ncm_500["ss_frac"], 5),
        "noncm_500_ks": round(st_ncm_500["ks"], 5),
        "cm_500_m1": round(st_cm_500["m1"], 5),
        "cm_500_m2": round(st_cm_500["m2"], 5),
        "cm_500_m4": round(st_cm_500["m4"], 5),
        "cm_500_m2_p1mod3": round(st_cm_500["m2_p1mod3"], 5),
        "cm_500_ss_count": st_cm_500["ss_count"],
        "cm_500_ss_frac": round(st_cm_500["ss_frac"], 5),
        "cm_500_p2mod3_count": st_cm_500["p2mod3_count"],
        "cm_500_ss_p2mod3_count": st_cm_500["ss_p2mod3_count"],
        "cm_500_ss_p2mod3_frac": round(st_cm_500["ss_p2mod3_frac"], 5),
        "cm_500_ss_p1mod3_count": cm_p1mod3_zero_count,
        "cm_500_ks": round(st_cm_500["ks"], 5),
        "ks_ratio_cm_to_noncm_500": round(st_cm_500["ks"] / st_ncm_500["ks"], 3),
        "noncm_400_m1": round(st_ncm_400["m1"], 5),
        "noncm_400_m2": round(st_ncm_400["m2"], 5),
        "noncm_400_m4": round(st_ncm_400["m4"], 5),
        "noncm_400_ss_frac": round(st_ncm_400["ss_frac"], 5),
        "noncm_400_ks": round(st_ncm_400["ks"], 5),
        "cm_400_m1": round(st_cm_400["m1"], 5),
        "cm_400_m2": round(st_cm_400["m2"], 5),
        "cm_400_m4": round(st_cm_400["m4"], 5),
        "cm_400_ss_frac": round(st_cm_400["ss_frac"], 5),
        "cm_400_ks": round(st_cm_400["ks"], 5),
        "noncm_m2_within_004": noncm_m2_ok,
        "noncm_m4_within_004": noncm_m4_ok,
        "noncm_ss_lt_5pct": noncm_ss_lt_5pct,
        "cm_p2mod3_all_zero": cm_p2mod3_all_zero,
        "cm_m2_within_004": cm_m2_near_025,
        "ks_separation_gt_5x": ks_separation_gt_5x,
        "hypothesis_supported": hypothesis_supported,
        "violations": violations,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

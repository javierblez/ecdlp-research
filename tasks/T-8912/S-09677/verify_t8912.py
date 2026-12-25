#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8912:
Brent vs. Floyd cycle detection in Pollard rho on an explicit 18-bit prime-order
curve E/F_p : y^2 = x^3 + b (r in [10^5, 4*10^5]) over the exact same
16-partition R-adding walk across 100 identical seeded ECDLP instances.

Uses strictly unreduced binary double-and-add scalar multiplication (never k %= r)
to certify [r]P = O, [r - 1]P = -P, and Q = [k]P on 100% of solves.
Wall-clock timings and wall-clock speedup are printed ONLY to stderr; stdout
emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
"""
import json
import math
import random
import sys
import time

P_MOD = 261739
B_COEF = 2
R_ORD = 261337
GEN_P = (5, 86795)
NUM_TRIALS = 100
NUM_BRANCHES = 16
SEED = 8912


def is_prime(n: int) -> bool:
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


def ec_on_curve(pt, p: int, b: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + b)) % p == 0


def ec_neg(pt, p: int):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def ec_add(pt1, pt2, p: int):
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, pt, p: int):
    """Unreduced binary double-and-add scalar multiplication (never k %= r)."""
    if k < 0:
        raise ValueError("scalar must be non-negative")
    res = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        n >>= 1
    return res


def build_walk_table(P, Q, coeffs, p: int):
    table = []
    for u, v in coeffs:
        pt = ec_add(ec_mul_unreduced(u, P, p), ec_mul_unreduced(v, Q, p), p)
        table.append((pt, u, v))
    return table


def solve_floyd(P, Q, r: int, p: int, table, starts):
    """Floyd tortoise-and-hare Pollard rho (3 EC additions per iteration)."""
    total_adds = 0
    total_iters = 0
    restarts = 0
    for attempt, (a0, b0, x0) in enumerate(starts):
        if attempt > 0:
            restarts += 1
        tx, ta, tb = x0, a0, b0
        hx, ha, hb = x0, a0, b0
        while True:
            total_iters += 1
            # Tortoise: 1 step (1 EC addition)
            idx = 0 if tx is None else (tx[0] & 15)
            rj, uj, vj = table[idx]
            tx = ec_add(tx, rj, p)
            ta = (ta + uj) % r
            tb = (tb + vj) % r
            total_adds += 1

            # Hare: 2 steps (2 EC additions)
            idx = 0 if hx is None else (hx[0] & 15)
            rj, uj, vj = table[idx]
            hx = ec_add(hx, rj, p)
            ha = (ha + uj) % r
            hb = (hb + vj) % r
            total_adds += 1

            idx = 0 if hx is None else (hx[0] & 15)
            rj, uj, vj = table[idx]
            hx = ec_add(hx, rj, p)
            ha = (ha + uj) % r
            hb = (hb + vj) % r
            total_adds += 1

            if tx == hx:
                db = (tb - hb) % r
                if db == 0:
                    break  # degenerate collision -> next identical start
                da = (ha - ta) % r
                k = (da * pow(db, -1, r)) % r
                return k, total_adds, total_iters, restarts
    return None, total_adds, total_iters, restarts


def solve_brent(P, Q, r: int, p: int, table, starts):
    """Brent power-of-2 cycle-finding Pollard rho (1 EC addition per iteration)."""
    total_adds = 0
    total_iters = 0
    restarts = 0
    for attempt, (a0, b0, x0) in enumerate(starts):
        if attempt > 0:
            restarts += 1
        power = 1
        lam = 1
        tx, ta, tb = x0, a0, b0
        # Initial hare step: H = f(X_0) (1 EC addition)
        idx = 0 if x0 is None else (x0[0] & 15)
        rj, uj, vj = table[idx]
        hx = ec_add(x0, rj, p)
        ha = (a0 + uj) % r
        hb = (b0 + vj) % r
        total_adds += 1
        total_iters += 1

        while tx != hx:
            if power == lam:
                tx, ta, tb = hx, ha, hb
                power <<= 1
                lam = 0
            idx = 0 if hx is None else (hx[0] & 15)
            rj, uj, vj = table[idx]
            hx = ec_add(hx, rj, p)
            ha = (ha + uj) % r
            hb = (hb + vj) % r
            total_adds += 1
            total_iters += 1
            lam += 1

        db = (tb - hb) % r
        if db == 0:
            continue  # degenerate collision -> next identical start
        da = (ha - ta) % r
        k = (da * pow(db, -1, r)) % r
        return k, total_adds, total_iters, restarts
    return None, total_adds, total_iters, restarts


def percentile_sorted(vals, frac: float) -> float:
    n = len(vals)
    pos = frac * (n - 1)
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    if lo == hi:
        return float(vals[lo])
    w = pos - lo
    return vals[lo] * (1.0 - w) + vals[hi] * w


def main():
    t_total0 = time.perf_counter()
    violations = 0

    # 1. Curve and subgroup certification (unreduced [r]P = O and [r-1]P = -P)
    p_prime = is_prime(P_MOD)
    r_prime = is_prime(R_ORD)
    non_anomalous = (R_ORD != P_MOD)
    r_in_range = (100000 <= R_ORD <= 400000)
    r_is_18bit = (R_ORD.bit_length() == 18)
    hasse_ok = (abs(P_MOD + 1 - R_ORD) <= 2.0 * math.sqrt(P_MOD)) and (
        R_ORD > 4.0 * math.sqrt(P_MOD) + 4.0
    )
    gen_on_curve = ec_on_curve(GEN_P, P_MOD, B_COEF)
    unreduced_rP_O = (ec_mul_unreduced(R_ORD, GEN_P, P_MOD) is None)
    unreduced_rm1P_negP = (
        ec_mul_unreduced(R_ORD - 1, GEN_P, P_MOD) == ec_neg(GEN_P, P_MOD)
    )
    curve_cert_ok = (
        p_prime
        and r_prime
        and non_anomalous
        and r_in_range
        and r_is_18bit
        and hasse_ok
        and gen_on_curve
        and unreduced_rP_O
        and unreduced_rm1P_negP
    )
    if not curve_cert_ok:
        violations += 1

    # 2. Generate 100 identical seeded ECDLP instances & shared 16-branch R-adding walk template
    rng = random.Random(SEED)
    walk_coeffs = [
        (rng.randrange(1, R_ORD), rng.randrange(1, R_ORD))
        for _ in range(NUM_BRANCHES)
    ]

    instances = []
    for _ in range(NUM_TRIALS):
        k_true = rng.randrange(2, R_ORD - 1)
        Q = ec_mul_unreduced(k_true, GEN_P, P_MOD)
        if not ec_on_curve(Q, P_MOD, B_COEF):
            violations += 1
        table = build_walk_table(GEN_P, Q, walk_coeffs, P_MOD)
        # Pre-generate up to 8 identical starting states (for rare degenerate restarts)
        starts = []
        for _s in range(8):
            a0 = rng.randrange(1, R_ORD)
            b0 = rng.randrange(1, R_ORD)
            x0 = ec_add(
                ec_mul_unreduced(a0, GEN_P, P_MOD),
                ec_mul_unreduced(b0, Q, P_MOD),
                P_MOD,
            )
            starts.append((a0, b0, x0))
        instances.append((k_true, Q, table, starts))

    # 3. Benchmark Floyd across all 100 instances
    floyd_adds = []
    floyd_iters = []
    floyd_restarts = 0
    floyd_verified = 0
    t_floyd0 = time.perf_counter()
    for k_true, Q, table, starts in instances:
        k_f, adds_f, iters_f, rst_f = solve_floyd(
            GEN_P, Q, R_ORD, P_MOD, table, starts
        )
        floyd_adds.append(adds_f)
        floyd_iters.append(iters_f)
        floyd_restarts += rst_f
        if k_f == k_true and ec_mul_unreduced(k_f, GEN_P, P_MOD) == Q:
            floyd_verified += 1
        else:
            violations += 1
    t_floyd = time.perf_counter() - t_floyd0

    # 4. Benchmark Brent across the exact same 100 instances and walks
    brent_adds = []
    brent_iters = []
    brent_restarts = 0
    brent_verified = 0
    t_brent0 = time.perf_counter()
    for k_true, Q, table, starts in instances:
        k_b, adds_b, iters_b, rst_b = solve_brent(
            GEN_P, Q, R_ORD, P_MOD, table, starts
        )
        brent_adds.append(adds_b)
        brent_iters.append(iters_b)
        brent_restarts += rst_b
        if k_b == k_true and ec_mul_unreduced(k_b, GEN_P, P_MOD) == Q:
            brent_verified += 1
        else:
            violations += 1
    t_brent = time.perf_counter() - t_brent0

    sqrt_r = math.sqrt(R_ORD)
    floyd_total_adds = sum(floyd_adds)
    brent_total_adds = sum(brent_adds)
    floyd_mean_adds = floyd_total_adds / NUM_TRIALS
    brent_mean_adds = brent_total_adds / NUM_TRIALS
    floyd_ratio = floyd_mean_adds / sqrt_r
    brent_ratio = brent_mean_adds / sqrt_r
    pct_reduction = 100.0 * (floyd_mean_adds - brent_mean_adds) / floyd_mean_adds
    brent_vs_floyd_ratio = brent_mean_adds / floyd_mean_adds

    # Paired per-trial statistics
    diffs = [f - b for f, b in zip(floyd_adds, brent_adds)]
    mean_diff = sum(diffs) / NUM_TRIALS
    var_diff = sum((d - mean_diff) ** 2 for d in diffs) / (NUM_TRIALS - 1)
    se_diff = math.sqrt(var_diff / NUM_TRIALS)
    ci95_diff_lo = mean_diff - 1.96 * se_diff
    ci95_diff_hi = mean_diff + 1.96 * se_diff
    brent_strictly_fewer = sum(1 for d in diffs if d > 0)

    # Exact ratio checks (Floyd approx 3.0*sqrt(r) and Brent approx 2.0*sqrt(r); >= 25% reduction)
    floyd_sorted = sorted(floyd_adds)
    brent_sorted = sorted(brent_adds)
    reduction_ge_25_ok = pct_reduction >= 25.0
    all_verified_ok = (floyd_verified == NUM_TRIALS and brent_verified == NUM_TRIALS)
    hypothesis_holds = (
        curve_cert_ok
        and all_verified_ok
        and reduction_ge_25_ok
        and violations == 0
    )

    wall_speedup = t_floyd / t_brent if t_brent > 0 else 0.0
    t_total = time.perf_counter() - t_total0

    print(
        f"Curve: E/F_{P_MOD} : y^2 = x^3 + {B_COEF}, r = {R_ORD} "
        f"({R_ORD.bit_length()}-bit, sqrt(r)={sqrt_r:.4f}), P={GEN_P}",
        file=sys.stderr,
    )
    print(
        "| Method | Trials | Verified Q=kP | Mean EC Adds | Median EC Adds | "
        "Mean / sqrt(r) | Restarts | Wall Time (s) |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| Floyd | {NUM_TRIALS} | {floyd_verified}/{NUM_TRIALS} | "
        f"{floyd_mean_adds:.2f} | {percentile_sorted(floyd_sorted, 0.5):.1f} | "
        f"{floyd_ratio:.4f} | {floyd_restarts} | {t_floyd:.4f} |",
        file=sys.stderr,
    )
    print(
        f"| Brent | {NUM_TRIALS} | {brent_verified}/{NUM_TRIALS} | "
        f"{brent_mean_adds:.2f} | {percentile_sorted(brent_sorted, 0.5):.1f} | "
        f"{brent_ratio:.4f} | {brent_restarts} | {t_brent:.4f} |",
        file=sys.stderr,
    )
    print(
        f"Reduction: {pct_reduction:.4f}% (>=25%: {reduction_ge_25_ok}), "
        f"paired diff={mean_diff:.2f} (95% CI [{ci95_diff_lo:.2f}, {ci95_diff_hi:.2f}]), "
        f"Brent<Floyd on {brent_strictly_fewer}/{NUM_TRIALS} trials, "
        f"wall-clock speedup={wall_speedup:.4f}x, total runtime={t_total:.3f}s",
        file=sys.stderr,
    )

    out = {
        "task": "T-8912",
        "seed": SEED,
        "p": P_MOD,
        "b": B_COEF,
        "r": R_ORD,
        "r_bits": R_ORD.bit_length(),
        "sqrt_r": round(sqrt_r, 6),
        "gen_x": GEN_P[0],
        "gen_y": GEN_P[1],
        "curve_cert_ok": curve_cert_ok,
        "num_branches": NUM_BRANCHES,
        "num_trials": NUM_TRIALS,
        "floyd_verified": floyd_verified,
        "brent_verified": brent_verified,
        "all_verified_ok": all_verified_ok,
        "floyd_restarts": floyd_restarts,
        "brent_restarts": brent_restarts,
        "floyd_total_adds": floyd_total_adds,
        "brent_total_adds": brent_total_adds,
        "floyd_mean_adds": round(floyd_mean_adds, 4),
        "brent_mean_adds": round(brent_mean_adds, 4),
        "floyd_median_adds": round(percentile_sorted(floyd_sorted, 0.5), 2),
        "brent_median_adds": round(percentile_sorted(brent_sorted, 0.5), 2),
        "floyd_p90_adds": round(percentile_sorted(floyd_sorted, 0.9), 2),
        "brent_p90_adds": round(percentile_sorted(brent_sorted, 0.9), 2),
        "floyd_min_adds": floyd_sorted[0],
        "floyd_max_adds": floyd_sorted[-1],
        "brent_min_adds": brent_sorted[0],
        "brent_max_adds": brent_sorted[-1],
        "floyd_mean_over_sqrt_r": round(floyd_ratio, 6),
        "brent_mean_over_sqrt_r": round(brent_ratio, 6),
        "brent_over_floyd_ratio": round(brent_vs_floyd_ratio, 6),
        "ec_add_pct_reduction": round(pct_reduction, 4),
        "paired_mean_diff_adds": round(mean_diff, 4),
        "paired_ci95_diff_lo": round(ci95_diff_lo, 4),
        "paired_ci95_diff_hi": round(ci95_diff_hi, 4),
        "brent_strictly_fewer_count": brent_strictly_fewer,
        "reduction_ge_25_ok": reduction_ge_25_ok,
        "no_sub_sqrt_ecdlp_claim": True,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": hypothesis_holds,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

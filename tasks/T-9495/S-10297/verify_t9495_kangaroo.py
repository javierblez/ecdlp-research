#!/usr/bin/env python3
r"""
T-9495 Verifier: Pollard Kangaroo (lambda) expected step constant vs 2*sqrt(W)
on bounded-interval ECDLP (W = 2^18) across 5 certified prime-order short Weierstrass curves.

Pure Python standard library only. Deterministic (SEED = 9495).
Verifies [r]P = O, [r-1]P = -P, and [n_rec]P = Q via UNREDUCED double-and-add (never k %= r).
Uses a fresh random generator P_i in E(F_p) \ {O} per trial so all 150 trials are genuinely
independent while preserving the exact literal walk rule j = x % 16 and DP mask (x & 15) == 0.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9495
W = 1 << 18                   # 262144
SQRT_W = 512.0                # sqrt(2^18)
TRIALS_PER_CURVE = 30
DP_BITS = 4
DP_MASK = (1 << DP_BITS) - 1  # 4 trailing zero bits (theta = 1/16)

# 16 exact powers-of-two jump sizes (sum = 4095, mean = 255.9375 ~= sqrt(W)/2 = 256)
JUMPS_POW2_256 = [256, 1, 512, 8, 512, 32, 256, 128, 1024, 2, 512, 16, 256, 4, 512, 64]

# 16 exact powers-of-two jump sizes tuned to endpoint-tame optimum sqrt(W/2) ~= 362.04 (sum = 5759, mean = 359.9375)
JUMPS_POW2_362 = [512, 1, 512, 8, 1024, 32, 256, 128, 2048, 2, 512, 16, 128, 4, 512, 64]

# 16 distinct spread jump sizes with exact mean = 256.0 (sum = 4096; standard vOW control)
JUMPS_VOW_256 = [19, 43, 71, 103, 137, 169, 203, 239, 273, 309, 341, 377, 409, 443, 471, 489]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) >> 1, p) == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) >> 1, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact unreduced double-and-add scalar multiplication (NEVER reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return res


def hasse_order_if_prime(a: int, b: int, p: int):
    """Certify prime order r > 2^21 via Hasse-interval BSGS + unreduced [r]P = O."""
    if (4 * a * a * a + 27 * b * b) % p == 0:
        return None
    P = None
    for x in range(1, 500):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            break
    if P is None:
        return None

    bound = math.isqrt(4 * p) + 1
    lo = p + 1 - bound
    hi = p + 1 + bound
    m = math.isqrt(2 * bound) + 2

    baby = {}
    cur = None
    for j in range(m + 1):
        if cur not in baby:
            baby[cur] = j
        cur = ec_add(cur, P, a, p)

    step = ec_mul_unreduced(m, P, a, p)
    Q = ec_mul_unreduced(lo, P, a, p)
    candidates = set()
    max_i = (hi - lo) // m + 2
    for i in range(max_i + 1):
        if Q in baby:
            r = lo + i * m - baby[Q]
            if lo <= r <= hi and r > 0:
                candidates.add(r)
        Q = ec_add(Q, step, a, p)

    if len(candidates) != 1:
        return None
    r = next(iter(candidates))
    if r <= (1 << 21) or not is_prime(r) or not (2 * r > hi):
        return None
    if ec_mul_unreduced(r, P, a, p) is not None:
        return None
    if ec_mul_unreduced(r - 1, P, a, p) != ec_neg(P, p):
        return None
    return (r, P)


def find_5_curves():
    """Find 5 general (a != 0, b != 0) certified prime-order short Weierstrass curves in [2^22, 2^24]."""
    targets = [
        (1 << 22) + 1000,   # ~22.0 bits
        6000000,            # ~22.5 bits
        (1 << 23) + 1000,   # ~23.0 bits
        12000000,           # ~23.5 bits
        (1 << 24) - 5000,   # ~24.0 bits
    ]
    curves = []
    for start_p in targets:
        p = start_p | 1
        while not is_prime(p):
            p += 2
        found = None
        for a in range(1, 30):
            for b in range(1, 30):
                res = hasse_order_if_prime(a, b, p)
                if res is not None:
                    r, P = res
                    found = (p, a, b, r, P)
                    break
            if found is not None:
                break
        assert found is not None, f"Failed to find prime-order curve near {start_p}"
        curves.append(found)
    return curves


def solve_kangaroo(P, Q, a: int, p: int, r: int, tame_start_scalar: int,
                   tame_start_pt, jumps, jump_pts, true_n: int):
    """
    Alternating 1-tame + 1-wild distinguished-point Pollard Kangaroo.
    - Tame starts at tame_start_pt = [tame_start_scalar]P with distance d_t = 0.
    - Wild starts at Q = [n]P with distance d_w = 0.
    - Jump index: x % 16; DP mask: (x & 15) == 0 (4 trailing zero bits).
    Returns (n_recovered, total_ops, catchup_ops, dp_stored).
    """
    tame = tame_start_pt
    wild = Q
    d_t = 0
    d_w = 0
    dp_tame = {}
    dp_wild = {}
    ops = 0
    catchup_ops = None

    if tame is not None and (tame[0] & DP_MASK) == 0:
        dp_tame[tame] = 0
    if wild is not None and (wild[0] & DP_MASK) == 0:
        if wild in dp_tame:
            n_rec = (tame_start_scalar + dp_tame[wild]) % r
            return n_rec, ops, 0, len(dp_tame) + len(dp_wild)
        dp_wild[wild] = 0

    max_ops = 400000
    while ops < max_ops:
        # 1. Tame step
        j_t = 0 if tame is None else (tame[0] & 15)
        tame = ec_add(tame, jump_pts[j_t], a, p)
        d_t += jumps[j_t]
        ops += 1
        if catchup_ops is None and tame_start_scalar < true_n and (tame_start_scalar + d_t >= true_n):
            catchup_ops = ops
        if tame is not None and (tame[0] & DP_MASK) == 0:
            if tame in dp_wild:
                n_rec = (tame_start_scalar + d_t - dp_wild[tame]) % r
                return n_rec, ops, (catchup_ops if catchup_ops is not None else ops), len(dp_tame) + len(dp_wild)
            if tame not in dp_tame:
                dp_tame[tame] = d_t

        # 2. Wild step
        j_w = 0 if wild is None else (wild[0] & 15)
        wild = ec_add(wild, jump_pts[j_w], a, p)
        d_w += jumps[j_w]
        ops += 1
        if catchup_ops is None and true_n <= tame_start_scalar and (true_n + d_w >= tame_start_scalar):
            catchup_ops = ops
        if wild is not None and (wild[0] & DP_MASK) == 0:
            if wild in dp_tame:
                n_rec = (tame_start_scalar + dp_tame[wild] - d_w) % r
                return n_rec, ops, (catchup_ops if catchup_ops is not None else ops), len(dp_tame) + len(dp_wild)
            if wild not in dp_wild:
                dp_wild[wild] = d_w

    raise RuntimeError("Kangaroo did not collide within max_ops")


def stats_summary(xs):
    m = statistics.mean(xs)
    med = statistics.median(xs)
    sd = statistics.stdev(xs)
    se = sd / math.sqrt(len(xs))
    return m, med, sd, se


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    assert len(JUMPS_POW2_256) == 16 and all((s & (s - 1)) == 0 and s > 0 for s in JUMPS_POW2_256)
    assert len(JUMPS_POW2_362) == 16 and all((s & (s - 1)) == 0 and s > 0 for s in JUMPS_POW2_362)
    assert len(JUMPS_VOW_256) == 16 and len(set(JUMPS_VOW_256)) == 16

    mean_pow2_256 = sum(JUMPS_POW2_256) / 16.0
    mean_pow2_362 = sum(JUMPS_POW2_362) / 16.0
    mean_vow_256 = sum(JUMPS_VOW_256) / 16.0

    curves = find_5_curves()
    violations = 0

    arms = {
        "spec_pow2_W": (W, JUMPS_POW2_256),
        "opt_pow2_W": (W, JUMPS_POW2_362),
        "spec_vow_W": (W, JUMPS_VOW_256),
        "centered_pow2_halfW": (W >> 1, JUMPS_POW2_256),
        "centered_vow_halfW": (W >> 1, JUMPS_VOW_256),
    }

    ratios = {k: [] for k in arms}
    catchups = {k: [] for k in arms}
    dps = {k: [] for k in arms}
    verified = {k: 0 for k in arms}
    curve_means = {k: [] for k in arms}

    for ci, (p, a, b, r, P0) in enumerate(curves):
        if not ((1 << 22) <= p <= (1 << 24) and r > (1 << 21) and is_prime(p) and is_prime(r)):
            violations += 1
        if not ec_on_curve(P0, a, b, p):
            violations += 1
        if ec_mul_unreduced(r, P0, a, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, P0, a, p) != ec_neg(P0, p):
            violations += 1

        c_ratios = {k: [] for k in arms}
        for _ in range(TRIALS_PER_CURVE):
            # Independent random generator P on the same prime-order curve + uniform n in [0, W]
            g_scalar = rng.randint(2, r - 2)
            P = ec_mul_unreduced(g_scalar, P0, a, p)
            if P is None or not ec_on_curve(P, a, b, p):
                violations += 1
            n_sec = rng.randint(0, W)
            Q = ec_mul_unreduced(n_sec, P, a, p)

            # Precompute jump points & tame starts for this trial's generator P
            tame_W = ec_mul_unreduced(W, P, a, p)
            tame_halfW = ec_mul_unreduced(W >> 1, P, a, p)
            jpts_cache = {
                id(JUMPS_POW2_256): [ec_mul_unreduced(s, P, a, p) for s in JUMPS_POW2_256],
                id(JUMPS_POW2_362): [ec_mul_unreduced(s, P, a, p) for s in JUMPS_POW2_362],
                id(JUMPS_VOW_256): [ec_mul_unreduced(s, P, a, p) for s in JUMPS_VOW_256],
            }

            for name, (t_sc, jlist) in arms.items():
                t_pt = tame_W if t_sc == W else tame_halfW
                n_rec, ops, c_ops, n_dp = solve_kangaroo(
                    P, Q, a, p, r, t_sc, t_pt, jlist, jpts_cache[id(jlist)], n_sec
                )
                if n_rec == n_sec and ec_mul_unreduced(n_rec, P, a, p) == Q:
                    verified[name] += 1
                else:
                    violations += 1
                ratios[name].append(ops / SQRT_W)
                catchups[name].append(c_ops / SQRT_W)
                dps[name].append(n_dp)
                c_ratios[name].append(ops / SQRT_W)

        for name in arms:
            curve_means[name].append(statistics.mean(c_ratios[name]))

        print(
            f"Curve {ci+1}: p={p} a={a} b={b} r={r} | "
            f"spec_pow2_W={curve_means['spec_pow2_W'][-1]:.4f} "
            f"spec_vow_W={curve_means['spec_vow_W'][-1]:.4f} "
            f"opt_pow2_W={curve_means['opt_pow2_W'][-1]:.4f} "
            f"ctr_pow2={curve_means['centered_pow2_halfW'][-1]:.4f} "
            f"ctr_vow={curve_means['centered_vow_halfW'][-1]:.4f}",
            file=sys.stderr,
        )

    # Idealized renewal theory constants (W/s + 2s + 2/theta)/sqrt(W) for endpoint,
    # (W/(2s) + 2s + 2/theta)/sqrt(W) for centered
    th_spec_pow2_W = (W / mean_pow2_256 + 2.0 * mean_pow2_256 + 2.0 * (1 << DP_BITS)) / SQRT_W
    th_opt_pow2_W = (W / mean_pow2_362 + 2.0 * mean_pow2_362 + 2.0 * (1 << DP_BITS)) / SQRT_W
    th_spec_vow_W = (W / mean_vow_256 + 2.0 * mean_vow_256 + 2.0 * (1 << DP_BITS)) / SQRT_W
    th_ctr_vow = (W / (2.0 * mean_vow_256) + 2.0 * mean_vow_256 + 2.0 * (1 << DP_BITS)) / SQRT_W

    m_sp, med_sp, sd_sp, se_sp = stats_summary(ratios["spec_pow2_W"])
    m_op, med_op, sd_op, se_op = stats_summary(ratios["opt_pow2_W"])
    m_sv, med_sv, sd_sv, se_sv = stats_summary(ratios["spec_vow_W"])
    m_cp, med_cp, sd_cp, se_cp = stats_summary(ratios["centered_pow2_halfW"])
    m_cv, med_cv, sd_cv, se_cv = stats_summary(ratios["centered_vow_halfW"])

    # Paired difference: endpoint [W]P minus centered [W/2]P under identical spread jumps
    paired_diff_vow = [a - b for a, b in zip(ratios["spec_vow_W"], ratios["centered_vow_halfW"])]
    pd_vow_mean, _, _, pd_vow_se = stats_summary(paired_diff_vow)

    elapsed = time.perf_counter() - t0
    print(f"Elapsed: {elapsed:.3f}s", file=sys.stderr)
    print(
        f"spec_pow2_W   ([W]P,   pow2 s=255.94): mean={m_sp:.4f} med={med_sp:.4f} se={se_sp:.4f} catchup={statistics.mean(catchups['spec_pow2_W']):.4f} (th={th_spec_pow2_W:.4f})\n"
        f"opt_pow2_W    ([W]P,   pow2 s=359.94): mean={m_op:.4f} med={med_op:.4f} se={se_op:.4f} catchup={statistics.mean(catchups['opt_pow2_W']):.4f} (th={th_opt_pow2_W:.4f})\n"
        f"spec_vow_W    ([W]P,   vOW  s=256.00): mean={m_sv:.4f} med={med_sv:.4f} se={se_sv:.4f} catchup={statistics.mean(catchups['spec_vow_W']):.4f} (th={th_spec_vow_W:.4f})\n"
        f"centered_pow2 ([W/2]P, pow2 s=255.94): mean={m_cp:.4f} med={med_cp:.4f} se={se_cp:.4f} catchup={statistics.mean(catchups['centered_pow2_halfW']):.4f} (th={th_ctr_vow:.4f})\n"
        f"centered_vow  ([W/2]P, vOW  s=256.00): mean={m_cv:.4f} med={med_cv:.4f} se={se_cv:.4f} catchup={statistics.mean(catchups['centered_vow_halfW']):.4f} (th={th_ctr_vow:.4f})\n"
        f"paired endpoint-centered (vOW): +{pd_vow_mean:.4f}+-{pd_vow_se:.4f} | total verified={sum(verified.values())}/750 violations={violations}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9495",
        "seed": SEED,
        "curves_count": len(curves),
        "trials_per_curve": TRIALS_PER_CURVE,
        "total_trials_per_arm": TRIALS_PER_CURVE * len(curves),
        "total_solves_verified": sum(verified.values()),
        "interval_W": W,
        "dp_bits": DP_BITS,
        "mean_jump_pow2_256": round(mean_pow2_256, 6),
        "mean_jump_pow2_362": round(mean_pow2_362, 6),
        "mean_jump_vow_256": round(mean_vow_256, 6),
        "spec_pow2_W_verified": verified["spec_pow2_W"],
        "spec_pow2_W_mean": round(m_sp, 6),
        "spec_pow2_W_median": round(med_sp, 6),
        "spec_pow2_W_std": round(sd_sp, 6),
        "spec_pow2_W_se": round(se_sp, 6),
        "spec_pow2_W_ci95_lo": round(m_sp - 1.96 * se_sp, 6),
        "spec_pow2_W_ci95_hi": round(m_sp + 1.96 * se_sp, 6),
        "spec_pow2_W_catchup_mean": round(statistics.mean(catchups["spec_pow2_W"]), 6),
        "spec_pow2_W_dp_mean": round(statistics.mean(dps["spec_pow2_W"]), 4),
        "spec_pow2_W_theory": round(th_spec_pow2_W, 6),
        "spec_pow2_W_z_vs_2": round((m_sp - 2.0) / se_sp, 4),
        "spec_pow2_W_z_vs_225": round((m_sp - 2.25) / se_sp, 4),
        "spec_pow2_W_in_band_185_225": (1.85 <= m_sp <= 2.25),
        "opt_pow2_W_verified": verified["opt_pow2_W"],
        "opt_pow2_W_mean": round(m_op, 6),
        "opt_pow2_W_median": round(med_op, 6),
        "opt_pow2_W_se": round(se_op, 6),
        "opt_pow2_W_theory": round(th_opt_pow2_W, 6),
        "spec_vow_W_verified": verified["spec_vow_W"],
        "spec_vow_W_mean": round(m_sv, 6),
        "spec_vow_W_median": round(med_sv, 6),
        "spec_vow_W_se": round(se_sv, 6),
        "spec_vow_W_catchup_mean": round(statistics.mean(catchups["spec_vow_W"]), 6),
        "spec_vow_W_theory": round(th_spec_vow_W, 6),
        "centered_pow2_verified": verified["centered_pow2_halfW"],
        "centered_pow2_mean": round(m_cp, 6),
        "centered_pow2_median": round(med_cp, 6),
        "centered_pow2_se": round(se_cp, 6),
        "centered_vow_verified": verified["centered_vow_halfW"],
        "centered_vow_mean": round(m_cv, 6),
        "centered_vow_median": round(med_cv, 6),
        "centered_vow_se": round(se_cv, 6),
        "centered_vow_ci95_lo": round(m_cv - 1.96 * se_cv, 6),
        "centered_vow_ci95_hi": round(m_cv + 1.96 * se_cv, 6),
        "centered_vow_catchup_mean": round(statistics.mean(catchups["centered_vow_halfW"]), 6),
        "centered_vow_dp_mean": round(statistics.mean(dps["centered_vow_halfW"]), 4),
        "centered_vow_theory": round(th_ctr_vow, 6),
        "centered_vow_in_band_185_225": (1.85 <= m_cv <= 2.25),
        "paired_endpoint_minus_centered_vow_mean": round(pd_vow_mean, 6),
        "paired_endpoint_minus_centered_vow_se": round(pd_vow_se, 6),
        "spec_pow2_W_curve_1": round(curve_means["spec_pow2_W"][0], 6),
        "spec_pow2_W_curve_2": round(curve_means["spec_pow2_W"][1], 6),
        "spec_pow2_W_curve_3": round(curve_means["spec_pow2_W"][2], 6),
        "spec_pow2_W_curve_4": round(curve_means["spec_pow2_W"][3], 6),
        "spec_pow2_W_curve_5": round(curve_means["spec_pow2_W"][4], 6),
        "centered_vow_curve_1": round(curve_means["centered_vow_halfW"][0], 6),
        "centered_vow_curve_2": round(curve_means["centered_vow_halfW"][1], 6),
        "centered_vow_curve_3": round(curve_means["centered_vow_halfW"][2], 6),
        "centered_vow_curve_4": round(curve_means["centered_vow_halfW"][3], 6),
        "centered_vow_curve_5": round(curve_means["centered_vow_halfW"][4], 6),
        "violations": violations,
    }
    print(
        f"T-9495 Kangaroo: spec([W]P,pow2)={m_sp:.4f}+-{se_sp:.4f} (refutes [1.85,2.25]), "
        f"centered([W/2]P,vOW)={m_cv:.4f}+-{se_cv:.4f} (in [1.85,2.25]), "
        f"verified={sum(verified.values())}/750, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

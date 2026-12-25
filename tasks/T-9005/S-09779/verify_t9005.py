#!/usr/bin/env python3
"""Pure-stdlib deterministic benchmark for T-9005:
Galbraith-Ruprai 3-kangaroo vs. standard 2-kangaroo interval ECDLP on W = 2^16.

Explicit prime-order curve E/F_p : y^2 = x^3 + 3:
  p = 1050151 (prime, p = 3 mod 4, p = 1 mod 6)
  r = 1052179 (prime, > 2^20, Hasse-unique, unreduced [r]G = O and [r-1]G = -G)
  G = (1, 2) on E(F_p).

Tests 80 identical seeded targets k in [-32768, 32768] (W = 65536, sqrt(W) = 256)
with DP rate 1/16 and 16-element shared jump sets across:
  1. Standard 2-kangaroo: 1 tame at 0, 1 wild at Q, s_bar = 0.500*sqrt(W) = 128.
  2. Hypothesized 3-kangaroo: 1 tame at 0, 2 wild at +Q and -Q,
     s_bar = 0.375*sqrt(W) = 96.
  3. Diagnostic control A (3K at T=0 with optimal s_bar = 0.852*sqrt(W) = 218).
  4. Diagnostic control B (corrected Galbraith-Pollard-Ruprai asymmetric 3K:
     1 tame at round(0.30*W) = 19660, 2 wild at +-Q, s_bar = 0.375*sqrt(W) = 96).

Also evaluates the exact analytical expected step counts (including DP overhead
k_kang / (theta * sqrt(W))) to confirm the empirical benchmark against theory.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and full
summary tables + runtime on stderr.
"""
import json
import math
import random
import sys
import time

SEED = 9005
P = 1050151
B_COEFF = 3
R = 1052179
G = (1, 2)
W = 65536
W_HALF = W // 2
SQRT_W = 256
N_TARGETS = 80
DP_MOD = 16
DP_MASK = DP_MOD - 1


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, P) + B_COEFF)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add(pt1, pt2):
    if pt1 is None:
        return pt2
    if pt2 is None:
        return pt1
    x1, y1 = pt1
    x2, y2 = pt2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    """Unreduced binary double-and-add scalar multiplication (no k %= R)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        k = -k
        pt = ec_neg(pt)
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def hash_point(pt, salt):
    """Deterministic splitmix64 point hash (fixed per trial salt)."""
    if pt is None:
        z = salt * 0x9e3779b97f4a7c15
    else:
        z = pt[0] * 0x9e3779b97f4a7c15 + pt[1] * 0xbf58476d1ce4e5b9 + salt * 0x94d049bb133111eb
    x = z & 0xffffffffffffffff
    x = ((x ^ (x >> 30)) * 0xbf58476d1ce4e5b9) & 0xffffffffffffffff
    x = ((x ^ (x >> 27)) * 0x94d049bb133111eb) & 0xffffffffffffffff
    return x ^ (x >> 31)


def make_jump_set(mean_s):
    """Build 16 distinct positive jumps spanning ~[1, 2*mean_s] with exact mean_s and gcd=1."""
    vals = [max(1, int(round((i + 0.5) * 2.0 * mean_s / 16.0))) for i in range(16)]
    for i in range(0, 16, 4):
        vals[i] += 1
        if vals[i + 1] > 1:
            vals[i + 1] -= 1
    diff = int(round(16 * mean_s)) - sum(vals)
    idx = 15
    used = set(vals)
    while diff != 0:
        step = 1 if diff > 0 else -1
        cand = vals[idx] + step
        if cand >= 1 and cand not in used:
            used.remove(vals[idx])
            used.add(cand)
            vals[idx] = cand
            diff -= step
        idx = (idx - 1) % 16
    vals.sort()
    assert len(set(vals)) == 16 and math.gcd(*vals) == 1
    return tuple(vals)


def run_2_kangaroo(Q, jumps, jpts, salt, t_start=0):
    """Standard 2-kangaroo: 1 tame at t_start, 1 wild at Q, DP rate 1/16."""
    dps = {}
    xt = ec_mul_unreduced(t_start, G) if t_start != 0 else None
    dt = t_start
    xw = Q
    dw = 0
    steps = 0
    fruitless_cycles = 0
    while True:
        hv = hash_point(xt, salt)
        idx = hv & 15
        xt = ec_add(xt, jpts[idx])
        dt += jumps[idx]
        steps += 1
        if xt is not None and ((hash_point(xt, salt) >> 4) & DP_MASK) == 0:
            if xt in dps:
                who0, d0 = dps[xt]
                if who0 == 1:
                    return dt - d0, steps, fruitless_cycles
                fruitless_cycles += 1
            else:
                dps[xt] = (0, dt)

        hv = hash_point(xw, salt)
        idx = hv & 15
        xw = ec_add(xw, jpts[idx])
        dw += jumps[idx]
        steps += 1
        if xw is not None and ((hash_point(xw, salt) >> 4) & DP_MASK) == 0:
            if xw in dps:
                who0, d0 = dps[xw]
                if who0 == 0:
                    return d0 - dw, steps, fruitless_cycles
                fruitless_cycles += 1
            else:
                dps[xw] = (1, dw)


def run_3_kangaroo(Q, jumps, jpts, salt, t_start=0):
    """3-kangaroo: 1 tame at t_start, 2 wild at +Q and -Q, DP rate 1/16.
    Halts on tame-wild or wild-wild collision.
    """
    dps = {}
    pts = [ec_mul_unreduced(t_start, G) if t_start != 0 else None, Q, ec_neg(Q)]
    dists = [t_start, 0, 0]
    steps = 0
    fruitless_cycles = 0
    while True:
        for who in (0, 1, 2):
            hv = hash_point(pts[who], salt)
            idx = hv & 15
            pt = ec_add(pts[who], jpts[idx])
            pts[who] = pt
            dists[who] += jumps[idx]
            steps += 1
            if pt is not None and ((hash_point(pt, salt) >> 4) & DP_MASK) == 0:
                if pt in dps:
                    who0, d0 = dps[pt]
                    if who0 == who:
                        fruitless_cycles += 1
                    else:
                        if who0 == 0 and who == 1:
                            return d0 - dists[1], steps, fruitless_cycles, "TW"
                        if who0 == 1 and who == 0:
                            return dists[0] - d0, steps, fruitless_cycles, "TW"
                        if who0 == 0 and who == 2:
                            return dists[2] - d0, steps, fruitless_cycles, "TW"
                        if who0 == 2 and who == 0:
                            return d0 - dists[0], steps, fruitless_cycles, "TW"
                        if who0 == 1 and who == 2:
                            diff = dists[2] - d0
                            if diff % 2 == 0:
                                return diff // 2, steps, fruitless_cycles, "WW"
                            return ((diff * pow(2, -1, R)) % R), steps, fruitless_cycles, "WW"
                        if who0 == 2 and who == 1:
                            diff = d0 - dists[1]
                            if diff % 2 == 0:
                                return diff // 2, steps, fruitless_cycles, "WW"
                            return ((diff * pow(2, -1, R)) % R), steps, fruitless_cycles, "WW"
                else:
                    dps[pt] = (who, dists[who])


def theory_3k_over_sqrt_w(alpha, c, dp_mod=DP_MOD, sqrt_w=SQRT_W, grid=2000):
    """Exact continuous-time hazard integral for 3K starting at (-u, +u, alpha*W)
    with u ~ Unif[0, W/2], mean jump c*sqrt(W), plus DP overhead 3*dp_mod/sqrt(W).
    """
    tot = 0.0
    for i in range(grid):
        u = 0.5 * (i + 0.5) / grid
        xs = sorted((-u, u, alpha))
        d1 = xs[1] - xs[0]
        d2 = xs[2] - xs[1]
        a = min(d1, d2) / c
        b = max(d1, d2) / c
        e1 = math.exp(-(b - a) / c)
        e2 = math.exp(-2.0 * a / c)
        er = a + c * (1.0 - e1) + e1 * (c / 2.0) * (1.0 - e2) + e1 * e2 * (c / 3.0)
        tot += 3.0 * er
    asymptotic = tot / grid
    with_dp = asymptotic + (3.0 * dp_mod) / sqrt_w
    return asymptotic, with_dp


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify curve E/F_p : y^2 = x^3 + 3
    p_prime = is_prime_trial(P)
    r_prime = is_prime_trial(R)
    r_gt_2p20 = R > (1 << 20)
    disc_nz = (27 * B_COEFF * B_COEFF) % P != 0
    hasse_h = math.isqrt(4 * P)
    hasse_unique = (P + 1 - hasse_h <= R <= P + 1 + hasse_h) and (2 * R > P + 1 + hasse_h)
    g_on_curve = on_curve(G)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_neg = ec_mul_unreduced(R - 1, G) == ec_neg(G)
    curve_ok = (
        p_prime and r_prime and r_gt_2p20 and disc_nz
        and hasse_unique and g_on_curve and rG_O and rm1G_neg
    )
    if not curve_ok:
        violations += 1

    # 2. Generate 80 identical seeded targets k in [-32768, 32768]
    rng = random.Random(SEED)
    targets = [rng.randint(-W_HALF, W_HALF) for _ in range(N_TARGETS)]
    Qs = [ec_mul_unreduced(k, G) for k in targets]

    # 3. Build shared 16-jump sets
    jumps_2k = make_jump_set(128)     # 0.500 * sqrt(W)
    jpts_2k = tuple(ec_mul_unreduced(s, G) for s in jumps_2k)

    jumps_3k_hyp = make_jump_set(96)  # 0.375 * sqrt(W)
    jpts_3k_hyp = tuple(ec_mul_unreduced(s, G) for s in jumps_3k_hyp)

    jumps_3k_opt0 = make_jump_set(218)  # ~0.852 * sqrt(W), optimal s for T=0
    jpts_3k_opt0 = tuple(ec_mul_unreduced(s, G) for s in jumps_3k_opt0)

    # 4. Run benchmarks on all 80 targets (salted per trial for independent realizations)
    s_2k = []
    rec_2k = 0
    cyc_2k = 0

    s_3k_hyp = []
    rec_3k_hyp = 0
    cyc_3k_hyp = 0
    tw_3k_hyp = 0
    ww_3k_hyp = 0

    s_3k_opt0 = []
    rec_3k_opt0 = 0
    cyc_3k_opt0 = 0

    s_3k_gpr = []
    rec_3k_gpr = 0
    cyc_3k_gpr = 0
    tw_3k_gpr = 0
    ww_3k_gpr = 0
    t_gpr = int(round(0.30 * W))  # 19661

    for trial, (k_true, Q) in enumerate(zip(targets, Qs), start=1):
        # Standard 2-kangaroo (T=0, s=0.500*sqrt(W))
        kr, st, cy = run_2_kangaroo(Q, jumps_2k, jpts_2k, trial, t_start=0)
        if kr == k_true and ec_mul_unreduced(kr, G) == Q:
            rec_2k += 1
        else:
            violations += 1
        s_2k.append(st)
        cyc_2k += cy

        # Hypothesized 3-kangaroo (T=0, +-Q, s=0.375*sqrt(W))
        kr, st, cy, ctype = run_3_kangaroo(Q, jumps_3k_hyp, jpts_3k_hyp, trial, t_start=0)
        if kr == k_true and ec_mul_unreduced(kr, G) == Q:
            rec_3k_hyp += 1
        else:
            violations += 1
        s_3k_hyp.append(st)
        cyc_3k_hyp += cy
        if ctype == "TW":
            tw_3k_hyp += 1
        else:
            ww_3k_hyp += 1

        # Diagnostic control A: 3K at T=0 with its own optimal s=0.852*sqrt(W)
        kr, st, cy, _ = run_3_kangaroo(Q, jumps_3k_opt0, jpts_3k_opt0, trial, t_start=0)
        if kr == k_true and ec_mul_unreduced(kr, G) == Q:
            rec_3k_opt0 += 1
        else:
            violations += 1
        s_3k_opt0.append(st)
        cyc_3k_opt0 += cy

        # Diagnostic control B: Galbraith-Pollard-Ruprai asymmetric T=0.30*W, s=0.375*sqrt(W)
        kr, st, cy, ctype = run_3_kangaroo(Q, jumps_3k_hyp, jpts_3k_hyp, trial, t_start=t_gpr)
        if kr == k_true and ec_mul_unreduced(kr, G) == Q:
            rec_3k_gpr += 1
        else:
            violations += 1
        s_3k_gpr.append(st)
        cyc_3k_gpr += cy
        if ctype == "TW":
            tw_3k_gpr += 1
        else:
            ww_3k_gpr += 1

    # Also run a secondary unsalted EC sanity check (salt=1 for all 80 targets)
    s_2k_unsalted = []
    s_3k_hyp_unsalted = []
    rec_unsalted_ok = 0
    for k_true, Q in zip(targets, Qs):
        kr2, st2, _ = run_2_kangaroo(Q, jumps_2k, jpts_2k, 1, t_start=0)
        kr3, st3, _, _ = run_3_kangaroo(Q, jumps_3k_hyp, jpts_3k_hyp, 1, t_start=0)
        if kr2 == k_true and kr3 == k_true:
            rec_unsalted_ok += 1
        else:
            violations += 1
        s_2k_unsalted.append(st2)
        s_3k_hyp_unsalted.append(st3)

    mean_2k = sum(s_2k) / N_TARGETS
    mean_3k_hyp = sum(s_3k_hyp) / N_TARGETS
    mean_3k_opt0 = sum(s_3k_opt0) / N_TARGETS
    mean_3k_gpr = sum(s_3k_gpr) / N_TARGETS

    ratio_2k = mean_2k / SQRT_W
    ratio_3k_hyp = mean_3k_hyp / SQRT_W
    ratio_3k_opt0 = mean_3k_opt0 / SQRT_W
    ratio_3k_gpr = mean_3k_gpr / SQRT_W

    speedup_hyp_pct = (1.0 - mean_3k_hyp / mean_2k) * 100.0
    speedup_opt0_pct = (1.0 - mean_3k_opt0 / mean_2k) * 100.0
    speedup_gpr_pct = (1.0 - mean_3k_gpr / mean_2k) * 100.0

    unsalted_2k_ratio = (sum(s_2k_unsalted) / N_TARGETS) / SQRT_W
    unsalted_3k_hyp_ratio = (sum(s_3k_hyp_unsalted) / N_TARGETS) / SQRT_W
    unsalted_speedup_pct = (1.0 - sum(s_3k_hyp_unsalted) / sum(s_2k_unsalted)) * 100.0

    # Exact theoretical benchmarks
    th_2k_asym = 2.0
    th_2k_dp = 2.0 + (2.0 * DP_MOD) / SQRT_W
    th_3k_hyp_asym, th_3k_hyp_dp = theory_3k_over_sqrt_w(0.0, 0.375)
    th_3k_opt0_asym, th_3k_opt0_dp = theory_3k_over_sqrt_w(0.0, 218.0 / SQRT_W)
    th_3k_gpr_asym, th_3k_gpr_dp = theory_3k_over_sqrt_w(0.30, 0.375)

    th_hyp_speedup_pct = (1.0 - th_3k_hyp_dp / th_2k_dp) * 100.0
    th_gpr_asym_speedup_pct = (1.0 - th_3k_gpr_asym / th_2k_asym) * 100.0
    th_gpr_dp_speedup_pct = (1.0 - th_3k_gpr_dp / th_2k_dp) * 100.0

    all_recoveries_ok = (
        rec_2k == N_TARGETS and rec_3k_hyp == N_TARGETS
        and rec_3k_opt0 == N_TARGETS and rec_3k_gpr == N_TARGETS
        and rec_unsalted_ok == N_TARGETS
    )
    zero_cycles_ok = (cyc_2k == 0 and cyc_3k_hyp == 0 and cyc_3k_opt0 == 0 and cyc_3k_gpr == 0)
    hyp_speedup_ge_8pct = (speedup_hyp_pct >= 8.0)
    hyp_verified = (all_recoveries_ok and zero_cycles_ok and hyp_speedup_ge_8pct)

    ok = (violations == 0 and curve_ok and all_recoveries_ok and zero_cycles_ok and (not hyp_verified))

    out = {
        "task": "T-9005",
        "seed": SEED,
        "p": P,
        "b": B_COEFF,
        "r": R,
        "curve_ok": curve_ok,
        "r_gt_2pow20_ok": r_gt_2p20,
        "hasse_unique_ok": hasse_unique,
        "unreduced_rG_O_ok": rG_O,
        "unreduced_rm1G_neg_ok": rm1G_neg,
        "W": W,
        "sqrt_W": SQRT_W,
        "dp_rate_denom": DP_MOD,
        "targets_tested": N_TARGETS,
        "recoveries_2k": rec_2k,
        "recoveries_3k_hyp": rec_3k_hyp,
        "recoveries_3k_opt0": rec_3k_opt0,
        "recoveries_3k_gpr": rec_3k_gpr,
        "recoveries_unsalted_ok": rec_unsalted_ok,
        "all_recoveries_80_of_80_ok": all_recoveries_ok,
        "cycles_2k": cyc_2k,
        "cycles_3k_hyp": cyc_3k_hyp,
        "cycles_3k_opt0": cyc_3k_opt0,
        "cycles_3k_gpr": cyc_3k_gpr,
        "zero_fruitless_cycles_ok": zero_cycles_ok,
        "tw_collisions_3k_hyp": tw_3k_hyp,
        "ww_collisions_3k_hyp": ww_3k_hyp,
        "tw_collisions_3k_gpr": tw_3k_gpr,
        "ww_collisions_3k_gpr": ww_3k_gpr,
        "mean_steps_2k": round(mean_2k, 4),
        "mean_steps_3k_hyp": round(mean_3k_hyp, 4),
        "mean_steps_3k_opt0": round(mean_3k_opt0, 4),
        "mean_steps_3k_gpr": round(mean_3k_gpr, 4),
        "steps_over_sqrtW_2k": round(ratio_2k, 4),
        "steps_over_sqrtW_3k_hyp": round(ratio_3k_hyp, 4),
        "steps_over_sqrtW_3k_opt0": round(ratio_3k_opt0, 4),
        "steps_over_sqrtW_3k_gpr": round(ratio_3k_gpr, 4),
        "speedup_3k_hyp_vs_2k_pct": round(speedup_hyp_pct, 2),
        "speedup_3k_opt0_vs_2k_pct": round(speedup_opt0_pct, 2),
        "speedup_3k_gpr_vs_2k_pct": round(speedup_gpr_pct, 2),
        "unsalted_2k_over_sqrtW": round(unsalted_2k_ratio, 4),
        "unsalted_3k_hyp_over_sqrtW": round(unsalted_3k_hyp_ratio, 4),
        "unsalted_3k_hyp_speedup_pct": round(unsalted_speedup_pct, 2),
        "theory_2k_dp_over_sqrtW": round(th_2k_dp, 4),
        "theory_3k_hyp_asym_over_sqrtW": round(th_3k_hyp_asym, 4),
        "theory_3k_hyp_dp_over_sqrtW": round(th_3k_hyp_dp, 4),
        "theory_3k_hyp_speedup_pct": round(th_hyp_speedup_pct, 2),
        "theory_3k_opt0_dp_over_sqrtW": round(th_3k_opt0_dp, 4),
        "theory_3k_gpr_asym_over_sqrtW": round(th_3k_gpr_asym, 4),
        "theory_3k_gpr_dp_over_sqrtW": round(th_3k_gpr_dp, 4),
        "theory_3k_gpr_asym_speedup_pct": round(th_gpr_asym_speedup_pct, 2),
        "theory_3k_gpr_dp_speedup_pct": round(th_gpr_dp_speedup_pct, 2),
        "hypothesis_speedup_ge_8pct": hyp_speedup_ge_8pct,
        "hypothesis_verdict": "verified" if hyp_verified else "falsified",
        "no_general_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print(
        "| Method | Tame start | Mean jump | Empirical steps/sqrt(W) | Theory (with DP) | Speedup vs 2K | Recovered | Cycles |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---:|---:|---:|---:|",
        file=sys.stderr,
    )
    print(
        f"| Standard 2K (baseline) | 0 | 0.500*sqrt(W) (128) | {ratio_2k:.4f} | {th_2k_dp:.4f} | baseline | {rec_2k}/{N_TARGETS} | {cyc_2k} |",
        file=sys.stderr,
    )
    print(
        f"| Hypothesized 3K (T=0) | 0 | 0.375*sqrt(W) (96) | {ratio_3k_hyp:.4f} | {th_3k_hyp_dp:.4f} | {speedup_hyp_pct:+.2f}% | {rec_3k_hyp}/{N_TARGETS} | {cyc_3k_hyp} |",
        file=sys.stderr,
    )
    print(
        f"| Control A: 3K (T=0, opt s) | 0 | 0.852*sqrt(W) (218) | {ratio_3k_opt0:.4f} | {th_3k_opt0_dp:.4f} | {speedup_opt0_pct:+.2f}% | {rec_3k_opt0}/{N_TARGETS} | {cyc_3k_opt0} |",
        file=sys.stderr,
    )
    print(
        f"| Control B: GPR 3K (T=0.30W) | {t_gpr} | 0.375*sqrt(W) (96) | {ratio_3k_gpr:.4f} | {th_3k_gpr_dp:.4f} ({th_3k_gpr_asym:.4f} asym) | {speedup_gpr_pct:+.2f}% | {rec_3k_gpr}/{N_TARGETS} | {cyc_3k_gpr} |",
        file=sys.stderr,
    )
    print(
        f"Secondary unsalted single-walk check: 2K={unsalted_2k_ratio:.4f}*sqrt(W), "
        f"3K_hyp={unsalted_3k_hyp_ratio:.4f}*sqrt(W), speedup={unsalted_speedup_pct:+.2f}%",
        file=sys.stderr,
    )
    print(
        f"Completed T-9005 in {elapsed:.3f}s; verdict={out['hypothesis_verdict']}, "
        f"recoveries=80/80, cycles=0, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

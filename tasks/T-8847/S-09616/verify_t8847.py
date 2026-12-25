#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8847:
Non-negation vOW4-parity optimal mean jump c_opt = 1.00 vs. GPR4 negation+parity
c_opt = 0.50 across interval widths W in {2^14, 2^16, 2^18} on certified 24-bit
prime-order curve E/F_16778623: y^2 = x^3 + 7 (r = 16782949).

Uses real affine elliptic curve additions (Montgomery 4-batch inversion with
exact equivalence check to sequential affine addition), unreduced binary
double-and-add scalar multiplication (no k %= r shortcut), per-target paired
hash salting (avoiding functional-graph trunk correlation across targets on a
single curve while keeping all 4 algorithm/c runs identically paired per target),
and verifies unreduced Q = [k]G on 100% of all 1,200 solves.

Emits flat, timing-free ECDLP_RESULT_JSON to stdout; diagnostics to stderr.
"""
import json
import math
import random
import statistics
import sys
import time

# Certified 24-bit prime-order curve E/F_p: y^2 = x^3 + 7
P = 16778623
R = 16782949
A_COEF = 0
B_COEF = 7
G = (1, 5938391)
INV2_R = (R + 1) // 2

SEED = 8847
NUM_TARGETS = 100
NUM_JUMPS = 16
WIDTHS = (
    (14, 1 << 14, (1 << 3) - 1),  # W=2^14, sqrt=128, theta=1/8,  4/theta=32  = 0.25*sqrt(W)
    (16, 1 << 16, (1 << 4) - 1),  # W=2^16, sqrt=256, theta=1/16, 4/theta=64  = 0.25*sqrt(W)
    (18, 1 << 18, (1 << 5) - 1),  # W=2^18, sqrt=512, theta=1/32, 4/theta=128 = 0.25*sqrt(W)
)
C_VALUES = (0.50, 1.00)


def is_prime_exact(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    limit = math.isqrt(n)
    d = 3
    while d <= limit:
        if n % d == 0:
            return False
        d += 2
    return True


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A_COEF * x + B_COEF)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A_COEF) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    """Unreduced binary double-and-add scalar multiplication (NO k %= R)."""
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def batch4_add(pts, jpts):
    """Exact 4-way affine EC addition using Montgomery batch inversion.
    Falls back to individual ec_add if any denominator is zero or point is None.
    """
    p0, p1, p2, p3 = pts
    q0, q1, q2, q3 = jpts
    if p0 is None or p1 is None or p2 is None or p3 is None:
        return [ec_add(pts[i], jpts[i]) for i in range(4)]
    d0 = (q0[0] - p0[0]) % P
    d1 = (q1[0] - p1[0]) % P
    d2 = (q2[0] - p2[0]) % P
    d3 = (q3[0] - p3[0]) % P
    if d0 == 0 or d1 == 0 or d2 == 0 or d3 == 0:
        return [ec_add(pts[i], jpts[i]) for i in range(4)]

    m01 = (d0 * d1) % P
    m012 = (m01 * d2) % P
    m0123 = (m012 * d3) % P
    inv_all = pow(m0123, -1, P)

    inv3 = (inv_all * m012) % P
    inv_012 = (inv_all * d3) % P
    inv2 = (inv_012 * m01) % P
    inv_01 = (inv_012 * d2) % P
    inv1 = (inv_01 * d0) % P
    inv0 = (inv_01 * d1) % P

    lam0 = ((q0[1] - p0[1]) * inv0) % P
    x0 = (lam0 * lam0 - p0[0] - q0[0]) % P
    y0 = (lam0 * (p0[0] - x0) - p0[1]) % P

    lam1 = ((q1[1] - p1[1]) * inv1) % P
    x1 = (lam1 * lam1 - p1[0] - q1[0]) % P
    y1 = (lam1 * (p1[0] - x1) - p1[1]) % P

    lam2 = ((q2[1] - p2[1]) * inv2) % P
    x2 = (lam2 * lam2 - p2[0] - q2[0]) % P
    y2 = (lam2 * (p2[0] - x2) - p2[1]) % P

    lam3 = ((q3[1] - p3[1]) * inv3) % P
    x3 = (lam3 * lam3 - p3[0] - q3[0]) % P
    y3 = (lam3 * (p3[0] - x3) - p3[1]) % P

    return [(x0, y0), (x1, y1), (x2, y2), (x3, y3)]


def make_even_jumps(sqrt_w, c_val, rng):
    """Build 16 distinct positive even jumps with exact mean c_val * sqrt_w and gcd == 2."""
    mean_jump = int(round(c_val * sqrt_w))
    assert mean_jump >= 16 and mean_jump % 2 == 0
    target_sum = NUM_JUMPS * mean_jump
    hi_even = 2 * mean_jump - 2
    pool = list(range(2, hi_even + 1, 2))
    jumps = sorted(rng.sample(pool, NUM_JUMPS))
    jset = set(jumps)
    cur_sum = sum(jumps)
    while cur_sum != target_sum:
        idx = rng.randrange(NUM_JUMPS)
        delta = 2 if cur_sum < target_sum else -2
        cand = jumps[idx] + delta
        if cand >= 2 and cand not in jset:
            jset.remove(jumps[idx])
            jumps[idx] = cand
            jset.add(cand)
            cur_sum += delta
    jumps.sort()
    assert len(jumps) == NUM_JUMPS and len(set(jumps)) == NUM_JUMPS
    assert all(j > 0 and j % 2 == 0 for j in jumps)
    assert sum(jumps) == target_sum
    assert math.gcd(*jumps) == 2
    jump_pts = [ec_mul_unreduced(j, G) for j in jumps]
    return jumps, jump_pts


def solve_vow4(Q, W, dp_mask, jumps, jump_pts, t0_pt, t1_pt, mult, add):
    """Parity-separated non-negation vOW 4-kangaroo:
    T0 at W/2, T1 at W/2+1, W0 at Q, W1 at Q+G; 16 even jumps of exact mean c*sqrt(W).
    Uses per-trial paired hash salt (mult, add) on x-coordinate bits disjoint from DP mask.
    Returns (k_found, ops) where ops is total walk EC additions.
    """
    half_w = W // 2
    pts = [t0_pt, t1_pt, Q, ec_add(Q, G)]
    dists = [half_w, half_w + 1, 0, 1]
    herds = (0, 0, 1, 1)  # 0 = tame, 1 = wild
    dp_table = {}
    ops = 0

    for i in range(4):
        pt = pts[i]
        if pt is None:
            if herds[i] == 1:
                k_cand = (-dists[i]) % R
                if 0 <= k_cand < W and ec_mul_unreduced(k_cand, G) == Q:
                    return k_cand, ops
            continue
        if (pt[0] & dp_mask) == 0:
            prev = dp_table.get(pt)
            if prev is not None and prev[0] != herds[i]:
                k_cand = (dists[i] - prev[1]) % R if herds[i] == 0 else (prev[1] - dists[i]) % R
                if 0 <= k_cand < W and ec_mul_unreduced(k_cand, G) == Q:
                    return k_cand, ops
            elif prev is None:
                dp_table[pt] = (herds[i], dists[i])

    max_ops = 40 * W
    while ops < max_ops:
        idxs = [
            (((pts[i][0] * mult + add) >> 10) & 15) if pts[i] is not None else 0
            for i in range(4)
        ]
        jpts = [jump_pts[idxs[i]] for i in range(4)]
        new_pts = batch4_add(pts, jpts)
        for i in range(4):
            ops += 1
            pt = new_pts[i]
            pts[i] = pt
            dists[i] += jumps[idxs[i]]
            if pt is None:
                continue
            if (pt[0] & dp_mask) == 0:
                prev = dp_table.get(pt)
                if prev is not None:
                    if prev[0] != herds[i]:
                        if herds[i] == 0:
                            k_cand = (dists[i] - prev[1]) % R
                        else:
                            k_cand = (prev[1] - dists[i]) % R
                        if 0 <= k_cand < W and ec_mul_unreduced(k_cand, G) == Q:
                            return k_cand, ops
                else:
                    dp_table[pt] = (herds[i], dists[i])
    return None, ops


def solve_gpr4(Q, W, dp_mask, jumps, jump_pts, t0_pos, t0_pt, t1_pt, neg_half_G, mult, add):
    """Galbraith-Pollard-Ruprai (GPR 2010) 4-kangaroo with negation and parity:
    T0 at 0.28*W (even), T1 at 0.28*W+1 (odd), W+ at +(Q-(W/2)G), W- at -(Q-(W/2)G).
    Checks all useful collisions: (T, W+), (T, W-), and (W+, W-).
    """
    half_w = W // 2
    Qp = ec_add(Q, neg_half_G)
    if Qp is None:
        if ec_mul_unreduced(half_w, G) == Q:
            return half_w, 0
    pts = [t0_pt, t1_pt, Qp, ec_neg(Qp)]
    dists = [t0_pos, t0_pos + 1, 0, 0]
    tags = (0, 0, 1, -1)  # 0 = tame, +1 = wild +, -1 = wild -
    dp_table = {}
    ops = 0

    def try_resolve(tag_a, d_a, tag_b, d_b):
        if tag_a == tag_b:
            return None
        if tag_a == 0 and tag_b == 1:
            kp = d_a - d_b
        elif tag_a == 1 and tag_b == 0:
            kp = d_b - d_a
        elif tag_a == 0 and tag_b == -1:
            kp = d_b - d_a
        elif tag_a == -1 and tag_b == 0:
            kp = d_a - d_b
        elif tag_a == 1 and tag_b == -1:
            kp = ((d_b - d_a) * INV2_R) % R
        elif tag_a == -1 and tag_b == 1:
            kp = ((d_a - d_b) * INV2_R) % R
        else:
            return None
        k_cand = (half_w + kp) % R
        if 0 <= k_cand < W and ec_mul_unreduced(k_cand, G) == Q:
            return k_cand
        return None

    for i in range(4):
        pt = pts[i]
        if pt is None:
            continue
        if (pt[0] & dp_mask) == 0:
            prev = dp_table.get(pt)
            if prev is not None and prev[0] != tags[i]:
                k_cand = try_resolve(tags[i], dists[i], prev[0], prev[1])
                if k_cand is not None:
                    return k_cand, ops
            elif prev is None:
                dp_table[pt] = (tags[i], dists[i])

    max_ops = 40 * W
    while ops < max_ops:
        idxs = [
            (((pts[i][0] * mult + add) >> 10) & 15) if pts[i] is not None else 0
            for i in range(4)
        ]
        jpts = [jump_pts[idxs[i]] for i in range(4)]
        new_pts = batch4_add(pts, jpts)
        for i in range(4):
            ops += 1
            pt = new_pts[i]
            pts[i] = pt
            dists[i] += jumps[idxs[i]]
            if pt is None:
                continue
            if (pt[0] & dp_mask) == 0:
                prev = dp_table.get(pt)
                if prev is not None:
                    if prev[0] != tags[i]:
                        k_cand = try_resolve(tags[i], dists[i], prev[0], prev[1])
                        if k_cand is not None:
                            return k_cand, ops
                else:
                    dp_table[pt] = (tags[i], dists[i])
    return None, ops


def stats_summary(vals):
    n = len(vals)
    mean_v = sum(vals) / n
    med_v = statistics.median(vals)
    var_v = sum((x - mean_v) ** 2 for x in vals) / (n - 1)
    se_v = math.sqrt(var_v / n)
    return mean_v, med_v, se_v


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify E/F_16778623: y^2 = x^3 + 7
    p_prime = is_prime_exact(P)
    r_prime = is_prime_exact(R)
    r_gt_2p24 = R > (1 << 24)
    hasse_ok = abs(P + 1 - R) <= 2 * math.isqrt(P)
    g_on_curve = on_curve(G)
    r_times_g_is_o = ec_mul_unreduced(R, G) is None
    rm1_times_g_is_neg_g = ec_mul_unreduced(R - 1, G) == ec_neg(G)
    curve_certified = (
        p_prime and r_prime and r_gt_2p24 and hasse_ok
        and g_on_curve and r_times_g_is_o and rm1_times_g_is_neg_g
    )
    if not curve_certified:
        violations += 1

    # Spot-check batch4_add exact equivalence to ec_add
    test_pts = [ec_mul_unreduced(i * 137 + 5, G) for i in range(4)]
    test_jpts = [ec_mul_unreduced(i * 29 + 2, G) for i in range(4)]
    batch_equiv_ok = (
        batch4_add(test_pts, test_jpts)
        == [ec_add(test_pts[i], test_jpts[i]) for i in range(4)]
    )
    if not batch_equiv_ok:
        violations += 1

    out = {
        "task": "T-8847",
        "seed": SEED,
        "curve_p": P,
        "curve_r": R,
        "curve_b": B_COEF,
        "curve_certified": curve_certified,
        "p_prime_ok": p_prime,
        "r_prime_ok": r_prime,
        "r_gt_2p24_ok": r_gt_2p24,
        "hasse_ok": hasse_ok,
        "g_on_curve_ok": g_on_curve,
        "unreduced_rG_O_ok": r_times_g_is_o,
        "unreduced_rm1G_negG_ok": rm1_times_g_is_neg_g,
        "batch_equiv_ok": batch_equiv_ok,
        "targets_per_width": NUM_TARGETS,
        "total_solves_expected": len(WIDTHS) * NUM_TARGETS * 4,
    }

    total_solves_ok = 0
    vow_c100_lt_c050_widths = 0
    vow_ratio_le_090_widths = 0
    gpr_c050_le_215_widths = 0
    gpr_c050_lt_c100_widths = 0

    pooled_vow_c050 = []
    pooled_vow_c100 = []
    pooled_gpr_c050 = []
    pooled_gpr_c100 = []

    print(
        "| W | sqrt(W) | DP mask | Algorithm | c | Mean/sqrt(W) | Median/sqrt(W) | SE | Verified |",
        file=sys.stderr,
    )
    print("|---:|---:|---:|---|---:|---:|---:|---:|---:|", file=sys.stderr)

    for w_exp, W, dp_mask in WIDTHS:
        sqrt_w = math.isqrt(W)
        half_w = W // 2
        t0_gpr = int(round(0.28 * W))
        if t0_gpr % 2 != 0:
            t0_gpr += 1

        vow_t0_pt = ec_mul_unreduced(half_w, G)
        vow_t1_pt = ec_add(vow_t0_pt, G)
        gpr_t0_pt = ec_mul_unreduced(t0_gpr, G)
        gpr_t1_pt = ec_add(gpr_t0_pt, G)
        neg_half_G = ec_neg(vow_t0_pt)

        # 100 identical paired uniform targets k in [0, W-1] + paired walk hash salts
        t_rng = random.Random(SEED * 100 + w_exp)
        targets = [t_rng.randrange(0, W) for _ in range(NUM_TARGETS)]
        salts = [(t_rng.randrange(1, 1 << 24) | 1, t_rng.randrange(0, 1 << 24)) for _ in range(NUM_TARGETS)]
        Q_list = [ec_mul_unreduced(k, G) for k in targets]

        width_means = {}
        for c_val in C_VALUES:
            c_tag = "c050" if c_val < 0.75 else "c100"
            j_rng = random.Random(SEED * 1000 + w_exp * 10 + (5 if c_val < 0.75 else 10))
            jumps, jump_pts = make_even_jumps(sqrt_w, c_val, j_rng)
            if sum(jumps) != NUM_JUMPS * int(round(c_val * sqrt_w)):
                violations += 1

            # (a) vOW4-parity
            vow_ratios = []
            vow_ok = 0
            for k_true, Q, (mult, add) in zip(targets, Q_list, salts):
                k_found, ops = solve_vow4(
                    Q, W, dp_mask, jumps, jump_pts, vow_t0_pt, vow_t1_pt, mult, add
                )
                if k_found == k_true and ec_mul_unreduced(k_found, G) == Q:
                    vow_ok += 1
                    total_solves_ok += 1
                else:
                    violations += 1
                vow_ratios.append(ops / sqrt_w)

            vm, vmed, vse = stats_summary(vow_ratios)
            width_means[("vow4", c_tag)] = vm
            out[f"w{w_exp}_vow4_{c_tag}_mean"] = round(vm, 6)
            out[f"w{w_exp}_vow4_{c_tag}_median"] = round(vmed, 6)
            out[f"w{w_exp}_vow4_{c_tag}_se"] = round(vse, 6)
            out[f"w{w_exp}_vow4_{c_tag}_ok"] = vow_ok
            if c_tag == "c050":
                pooled_vow_c050.extend(vow_ratios)
            else:
                pooled_vow_c100.extend(vow_ratios)
            print(
                f"| 2^{w_exp} | {sqrt_w} | 0x{dp_mask:X} | vOW4-parity | {c_val:.2f} | "
                f"{vm:.4f} | {vmed:.4f} | {vse:.4f} | {vow_ok}/{NUM_TARGETS} |",
                file=sys.stderr,
            )

            # (b) GPR4 negation + parity
            gpr_ratios = []
            gpr_ok = 0
            for k_true, Q, (mult, add) in zip(targets, Q_list, salts):
                k_found, ops = solve_gpr4(
                    Q, W, dp_mask, jumps, jump_pts, t0_gpr, gpr_t0_pt, gpr_t1_pt, neg_half_G, mult, add
                )
                if k_found == k_true and ec_mul_unreduced(k_found, G) == Q:
                    gpr_ok += 1
                    total_solves_ok += 1
                else:
                    violations += 1
                gpr_ratios.append(ops / sqrt_w)

            gm, gmed, gse = stats_summary(gpr_ratios)
            width_means[("gpr4", c_tag)] = gm
            out[f"w{w_exp}_gpr4_{c_tag}_mean"] = round(gm, 6)
            out[f"w{w_exp}_gpr4_{c_tag}_median"] = round(gmed, 6)
            out[f"w{w_exp}_gpr4_{c_tag}_se"] = round(gse, 6)
            out[f"w{w_exp}_gpr4_{c_tag}_ok"] = gpr_ok
            if c_tag == "c050":
                pooled_gpr_c050.extend(gpr_ratios)
            else:
                pooled_gpr_c100.extend(gpr_ratios)
            print(
                f"| 2^{w_exp} | {sqrt_w} | 0x{dp_mask:X} | GPR4-neg    | {c_val:.2f} | "
                f"{gm:.4f} | {gmed:.4f} | {gse:.4f} | {gpr_ok}/{NUM_TARGETS} |",
                file=sys.stderr,
            )

        vow_ratio = width_means[("vow4", "c100")] / width_means[("vow4", "c050")]
        gpr_vs_vow_red = 1.0 - (width_means[("gpr4", "c050")] / width_means[("vow4", "c100")])
        out[f"w{w_exp}_vow4_c100_over_c050_ratio"] = round(vow_ratio, 6)
        out[f"w{w_exp}_gpr4_c050_vs_vow4_c100_reduction_pct"] = round(100.0 * gpr_vs_vow_red, 4)

        if width_means[("vow4", "c100")] < width_means[("vow4", "c050")]:
            vow_c100_lt_c050_widths += 1
        if vow_ratio <= 0.90:
            vow_ratio_le_090_widths += 1
        if width_means[("gpr4", "c050")] <= 2.15:
            gpr_c050_le_215_widths += 1
        if width_means[("gpr4", "c050")] < width_means[("gpr4", "c100")]:
            gpr_c050_lt_c100_widths += 1

    pv050_m, pv050_med, pv050_se = stats_summary(pooled_vow_c050)
    pv100_m, pv100_med, pv100_se = stats_summary(pooled_vow_c100)
    pg050_m, pg050_med, pg050_se = stats_summary(pooled_gpr_c050)
    pg100_m, pg100_med, pg100_se = stats_summary(pooled_gpr_c100)

    pooled_vow_ratio = pv100_m / pv050_m
    pooled_gpr_vs_vow_red = 1.0 - (pg050_m / pv100_m)

    paired_diffs = [g - v for g, v in zip(pooled_gpr_c050, pooled_vow_c100)]
    pd_mean, pd_med, pd_se = stats_summary(paired_diffs)

    # Clause (1): strictly lower on all 3/3 widths AND pooled ratio <= 0.90 (matching 2.25/2.75 = 0.8182)
    clause1_ok = (vow_c100_lt_c050_widths == 3) and (pooled_vow_ratio <= 0.90)
    # Clause (2): GPR4 c=0.50 mean <= 2.15 on all 3/3 widths AND pooled reduction vs vOW4 c=1.00 >= 10%
    clause2_ok = (gpr_c050_le_215_widths == 3) and (pooled_gpr_vs_vow_red >= 0.10)
    all_1200_ok = (total_solves_ok == 1200)
    hypothesis_holds = curve_certified and all_1200_ok and clause1_ok and clause2_ok

    out.update({
        "total_solves_ok": total_solves_ok,
        "all_1200_solves_verified": all_1200_ok,
        "pooled_vow4_c050_mean": round(pv050_m, 6),
        "pooled_vow4_c050_median": round(pv050_med, 6),
        "pooled_vow4_c050_se": round(pv050_se, 6),
        "pooled_vow4_c100_mean": round(pv100_m, 6),
        "pooled_vow4_c100_median": round(pv100_med, 6),
        "pooled_vow4_c100_se": round(pv100_se, 6),
        "pooled_gpr4_c050_mean": round(pg050_m, 6),
        "pooled_gpr4_c050_median": round(pg050_med, 6),
        "pooled_gpr4_c050_se": round(pg050_se, 6),
        "pooled_gpr4_c100_mean": round(pg100_m, 6),
        "pooled_gpr4_c100_median": round(pg100_med, 6),
        "pooled_gpr4_c100_se": round(pg100_se, 6),
        "pooled_vow4_c100_over_c050_ratio": round(pooled_vow_ratio, 6),
        "pooled_gpr4_c050_vs_vow4_c100_reduction_pct": round(100.0 * pooled_gpr_vs_vow_red, 4),
        "pooled_paired_diff_gpr4_minus_vow4_mean": round(pd_mean, 6),
        "pooled_paired_diff_gpr4_minus_vow4_se": round(pd_se, 6),
        "vow4_c100_lt_c050_widths": vow_c100_lt_c050_widths,
        "vow4_ratio_le_090_widths": vow_ratio_le_090_widths,
        "gpr4_c050_le_215_widths": gpr_c050_le_215_widths,
        "gpr4_c050_lt_c100_widths": gpr_c050_lt_c100_widths,
        "clause1_vow4_ok": clause1_ok,
        "clause2_gpr4_ok": clause2_ok,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "no_sub_sqrt_claim": True,
        "violations": violations,
        "ok": curve_certified and all_1200_ok and violations == 0,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"\nPooled (300 targets): vOW4 c=0.50 {pv050_m:.4f}+-{pv050_se:.4f}, "
        f"vOW4 c=1.00 {pv100_m:.4f}+-{pv100_se:.4f} (ratio={pooled_vow_ratio:.4f}); "
        f"GPR4 c=0.50 {pg050_m:.4f}+-{pg050_se:.4f}, GPR4 c=1.00 {pg100_m:.4f}+-{pg100_se:.4f}; "
        f"GPR4(0.50) vs vOW4(1.00) reduction = {100.0 * pooled_gpr_vs_vow_red:.2f}% "
        f"(paired diff {pd_mean:.4f}+-{pd_se:.4f})",
        file=sys.stderr,
    )
    print(f"Elapsed: {elapsed:.3f}s | Verdict: {out['hypothesis_verdict']} | Violations: {violations}", file=sys.stderr)
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic benchmark for T-9034:
2D distinguished-point Pollard / Gaudry-Schost kangaroo on k = k_1 + k_2*lambda
over (k_1, k_2) in [0, 255]^2 (W = 65536, sqrt(W) = 256) on y^2 = x^3 + 7.

Primary explicit j = 0 prime-order curve (26-bit, r > 2^26 >> 2^22):
  p      = 67111459 (prime, p = 7 mod 12)
  E      : y^2 = x^3 + 7
  r      = 67110493 (prime, Hasse-unique, unreduced [r]G = O and [r-1]G = -G)
  G      = (7, 28235752)
  beta   = 29565145  (beta^2 + beta + 1 = 0 mod p)
  lambda = 23019261  (lambda^2 + lambda + 1 = 0 mod r, phi(G) = [lambda]G)

Secondary r-independence control curve (22-bit, r > 2^22):
  p2 = 4250359, r2 = 4251817, G2 = (1, 585346), beta2 = 2406691, lam2 = 4196449.

Algorithm: 2D distinguished-point Gaudry-Schost Pollard kangaroo with 16
alternating positive 2D jump vectors (s_{1,j}, s_{2,j}) of exact mean
8.0 = 0.5 * W^{1/4} per axis, DP rate 1/8, and 1-EC-addition 2D torus-wrap
relaunch (using 4 precomputed stride-wrap offsets). Every single EC addition
(both walk steps and relaunch steps) is counted honestly in total EC steps.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON on stdout and full
summary table + runtime on stderr.
"""
import json
import math
import random
import sys
import time

SEED = 9034
L_SIDE = 256
W_AREA = L_SIDE * L_SIDE  # 65536
SQRT_W = 256
N_TARGETS = 50
DP_MOD = 8
DP_MASK = DP_MOD - 1

# Primary 26-bit curve E : y^2 = x^3 + 7 (r > 2^26 >> 2^22)
CURVE_PRIMARY = (67111459, 7, 67110493, (7, 28235752), 29565145, 23019261)
# Secondary 22-bit control curve E : y^2 = x^3 + 7 (r > 2^22) to confirm r-independence
CURVE_CONTROL = (4250359, 7, 4251817, (1, 585346), 2406691, 4196449)

# 16 alternating positive 2D jump vectors: mean per axis = 128/16 = 8.0 = 0.5 * W^{1/4}
ALT_JUMPS = (
    (2, 0), (5, 0), (9, 0), (13, 0), (17, 0), (21, 0), (27, 0), (34, 0),
    (0, 2), (0, 5), (0, 9), (0, 13), (0, 17), (0, 21), (0, 27), (0, 34),
)
# Gaudry-Schost centered 2D launch boxes of width 3*L/4 = 192:
#   Tame launch box:  [32, 224)^2  (centered at (128, 128))
#   Wild offset box:  [-96, 96)^2  (centered at (0, 0))
# Even at extreme corners (0,0) and (255,255), overlap is >= 64x64 = 4096 points.
LAUNCH_W = 192
TAME_LO = 32
TAME_HI = TAME_LO + LAUNCH_W  # 224
WILD_LO = -96
WILD_HI = WILD_LO + LAUNCH_W  # 96
STRIDE_X = 73   # gcd(73, 192) == 1
STRIDE_Y = 119  # gcd(119, 192) == 1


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


def ec_neg(pt, p):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def ec_add(pt1, pt2, p):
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


def ec_mul_unreduced(k, pt, p):
    """Strictly unreduced binary double-and-add scalar mul (no k %= r)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        k = -k
        pt = ec_neg(pt, p)
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def on_curve(pt, p, b):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def hash_point(pt, salt):
    if pt is None:
        z = salt * 0x9e3779b97f4a7c15
    else:
        z = pt[0] * 0x9e3779b97f4a7c15 + pt[1] * 0xbf58476d1ce4e5b9 + salt * 0x94d049bb133111eb
    x = z & 0xffffffffffffffff
    x = ((x ^ (x >> 30)) * 0xbf58476d1ce4e5b9) & 0xffffffffffffffff
    x = ((x ^ (x >> 27)) * 0x94d049bb133111eb) & 0xffffffffffffffff
    return x ^ (x >> 31)


def certify_curve(spec):
    p, b, r, G, beta, lam = spec
    p_prime = is_prime_trial(p)
    r_prime = is_prime_trial(r)
    p_mod3 = (p % 3 == 1)
    r_gt_2p22 = (r > (1 << 22))
    h = math.isqrt(4 * p)
    hasse_unique = (p + 1 - h <= r <= p + 1 + h) and (2 * r > p + 1 + h)
    g_on = on_curve(G, p, b)
    rG_O = ec_mul_unreduced(r, G, p) is None
    rm1G_neg = ec_mul_unreduced(r - 1, G, p) == ec_neg(G, p)
    beta_ok = ((beta * beta + beta + 1) % p == 0 and beta != 1)
    lam_ok = ((lam * lam + lam + 1) % r == 0 and lam != 1)
    phiG = ((beta * G[0]) % p, G[1])
    phi_eq_lamG = (phiG == ec_mul_unreduced(lam, G, p) and on_curve(phiG, p, b))
    ok = (
        p_prime and r_prime and p_mod3 and r_gt_2p22 and hasse_unique
        and g_on and rG_O and rm1G_neg and beta_ok and lam_ok and phi_eq_lamG
    )
    return ok, phiG


def run_2d_benchmark(spec, targets):
    p, b, r, G, beta, lam = spec
    curve_ok, phiG = certify_curve(spec)

    jump_pts = tuple(
        ec_add(ec_mul_unreduced(s1, G, p), ec_mul_unreduced(s2, phiG, p), p)
        for s1, s2 in ALT_JUMPS
    )
    # 4 precomputed 2D torus-wrap stride points over width LAUNCH_W = 192 (1 single EC add per relaunch)
    strides = {
        (False, False): (STRIDE_X, STRIDE_Y, ec_add(ec_mul_unreduced(STRIDE_X, G, p), ec_mul_unreduced(STRIDE_Y, phiG, p), p)),
        (True, False): (STRIDE_X - LAUNCH_W, STRIDE_Y, ec_add(ec_mul_unreduced(STRIDE_X - LAUNCH_W, G, p), ec_mul_unreduced(STRIDE_Y, phiG, p), p)),
        (False, True): (STRIDE_X, STRIDE_Y - LAUNCH_W, ec_add(ec_mul_unreduced(STRIDE_X, G, p), ec_mul_unreduced(STRIDE_Y - LAUNCH_W, phiG, p), p)),
        (True, True): (STRIDE_X - LAUNCH_W, STRIDE_Y - LAUNCH_W, ec_add(ec_mul_unreduced(STRIDE_X - LAUNCH_W, G, p), ec_mul_unreduced(STRIDE_Y - LAUNCH_W, phiG, p), p)),
    }
    t_init_pt = ec_add(ec_mul_unreduced(L_SIDE // 2, G, p), ec_mul_unreduced(L_SIDE // 2, phiG, p), p)

    total_steps_list = []
    walk_steps_list = []
    relaunch_steps_list = []
    exact_recovered = 0
    scalar_k_values = []
    max_trail = 3 * DP_MOD

    for trial, (k1_true, k2_true) in enumerate(targets, start=1):
        k_true = (k1_true + k2_true * lam) % r
        scalar_k_values.append(k_true)
        Q = ec_add(ec_mul_unreduced(k1_true, G, p), ec_mul_unreduced(k2_true, phiG, p), p)
        # Verify Q == [k_true]G
        if Q != ec_mul_unreduced(k_true, G, p):
            return {"curve_ok": False}

        t_ax, t_ay, t_apt = L_SIDE // 2, L_SIDE // 2, t_init_pt
        w_ax, w_ay, w_apt = 0, 0, Q
        tx, ty, tpt = t_ax, t_ay, t_apt
        wx, wy, wpt = w_ax, w_ay, w_apt
        tlen = 0
        wlen = 0
        dps = {}
        walk_steps = 0
        relaunch_steps = 0
        rec = None

        while True:
            # Tame step
            idx = hash_point(tpt, trial) & 15
            dx, dy = ALT_JUMPS[idx]
            tx += dx
            ty += dy
            tpt = ec_add(tpt, jump_pts[idx], p)
            walk_steps += 1
            tlen += 1
            if ((hash_point(tpt, trial) >> 4) & DP_MASK) == 0:
                if tpt in dps and dps[tpt][0] == 1:
                    _, owx, owy = dps[tpt]
                    rec = (tx - owx, ty - owy)
                    break
                dps[tpt] = (0, tx, ty)
                wrap_x = (t_ax + STRIDE_X >= TAME_HI)
                wrap_y = (t_ay + STRIDE_Y >= TAME_HI)
                sx, sy, spt = strides[(wrap_x, wrap_y)]
                t_ax += sx
                t_ay += sy
                t_apt = ec_add(t_apt, spt, p)
                relaunch_steps += 1
                tx, ty, tpt = t_ax, t_ay, t_apt
                tlen = 0
            elif tlen >= max_trail:
                wrap_x = (t_ax + STRIDE_X >= TAME_HI)
                wrap_y = (t_ay + STRIDE_Y >= TAME_HI)
                sx, sy, spt = strides[(wrap_x, wrap_y)]
                t_ax += sx
                t_ay += sy
                t_apt = ec_add(t_apt, spt, p)
                relaunch_steps += 1
                tx, ty, tpt = t_ax, t_ay, t_apt
                tlen = 0

            # Wild step
            idx = hash_point(wpt, trial) & 15
            dx, dy = ALT_JUMPS[idx]
            wx += dx
            wy += dy
            wpt = ec_add(wpt, jump_pts[idx], p)
            walk_steps += 1
            wlen += 1
            if ((hash_point(wpt, trial) >> 4) & DP_MASK) == 0:
                if wpt in dps and dps[wpt][0] == 0:
                    _, otx, oty = dps[wpt]
                    rec = (otx - wx, oty - wy)
                    break
                dps[wpt] = (1, wx, wy)
                wrap_x = (w_ax + STRIDE_X >= WILD_HI)
                wrap_y = (w_ay + STRIDE_Y >= WILD_HI)
                sx, sy, spt = strides[(wrap_x, wrap_y)]
                w_ax += sx
                w_ay += sy
                w_apt = ec_add(w_apt, spt, p)
                relaunch_steps += 1
                wx, wy, wpt = w_ax, w_ay, w_apt
                wlen = 0
            elif wlen >= max_trail:
                wrap_x = (w_ax + STRIDE_X >= WILD_HI)
                wrap_y = (w_ay + STRIDE_Y >= WILD_HI)
                sx, sy, spt = strides[(wrap_x, wrap_y)]
                w_ax += sx
                w_ay += sy
                w_apt = ec_add(w_apt, spt, p)
                relaunch_steps += 1
                wx, wy, wpt = w_ax, w_ay, w_apt
                wlen = 0

        tot = walk_steps + relaunch_steps
        total_steps_list.append(tot)
        walk_steps_list.append(walk_steps)
        relaunch_steps_list.append(relaunch_steps)
        if rec == (k1_true, k2_true):
            k_rec = (rec[0] + rec[1] * lam) % r
            if k_rec == k_true and ec_mul_unreduced(k_rec, G, p) == Q:
                exact_recovered += 1

    mean_total = sum(total_steps_list) / len(total_steps_list)
    mean_walk = sum(walk_steps_list) / len(walk_steps_list)
    mean_relaunch = sum(relaunch_steps_list) / len(relaunch_steps_list)
    ratio_w = mean_total / SQRT_W
    ratio_r = mean_total / math.sqrt(r)
    k_span_frac = (max(scalar_k_values) - min(scalar_k_values)) / r
    return {
        "curve_ok": curve_ok,
        "p": p,
        "b": b,
        "r": r,
        "beta": beta,
        "lam": lam,
        "exact_recovered": exact_recovered,
        "mean_total_steps": round(mean_total, 4),
        "mean_walk_steps": round(mean_walk, 4),
        "mean_relaunch_steps": round(mean_relaunch, 4),
        "ratio_to_sqrtW": round(ratio_w, 4),
        "ratio_to_sqrtR": round(ratio_r, 4),
        "k_span_frac_of_r": round(k_span_frac, 4),
        "in_band_1p8_to_3p5_ok": (1.8 <= ratio_w <= 3.5),
    }


def main():
    t0 = time.perf_counter()
    violations = 0

    rng = random.Random(SEED)
    targets = [(rng.randrange(L_SIDE), rng.randrange(L_SIDE)) for _ in range(N_TARGETS)]

    mean_jump_x = sum(j[0] for j in ALT_JUMPS) / len(ALT_JUMPS)
    mean_jump_y = sum(j[1] for j in ALT_JUMPS) / len(ALT_JUMPS)

    pri = run_2d_benchmark(CURVE_PRIMARY, targets)
    ctl = run_2d_benchmark(CURVE_CONTROL, targets)

    if not pri["curve_ok"] or not ctl["curve_ok"]:
        violations += 1
    if pri["exact_recovered"] != N_TARGETS or ctl["exact_recovered"] != N_TARGETS:
        violations += 1
    if not pri["in_band_1p8_to_3p5_ok"] or not ctl["in_band_1p8_to_3p5_ok"]:
        violations += 1

    ok = (
        violations == 0
        and pri["curve_ok"]
        and ctl["curve_ok"]
        and pri["exact_recovered"] == N_TARGETS
        and ctl["exact_recovered"] == N_TARGETS
        and pri["in_band_1p8_to_3p5_ok"]
        and ctl["in_band_1p8_to_3p5_ok"]
    )

    out = {
        "task": "T-9034",
        "seed": SEED,
        "box_side": L_SIDE,
        "W": W_AREA,
        "sqrt_W": SQRT_W,
        "targets_tested": N_TARGETS,
        "dp_rate_denom": DP_MOD,
        "mean_jump_per_axis": mean_jump_x,
        "mean_jump_matches_half_W_quarter_ok": (mean_jump_x == 8.0 and mean_jump_y == 8.0),
        "p": pri["p"],
        "b": pri["b"],
        "r": pri["r"],
        "beta": pri["beta"],
        "lambda": pri["lam"],
        "primary_curve_ok": pri["curve_ok"],
        "primary_exact_recovered": pri["exact_recovered"],
        "primary_mean_total_steps": pri["mean_total_steps"],
        "primary_mean_walk_steps": pri["mean_walk_steps"],
        "primary_mean_relaunch_steps": pri["mean_relaunch_steps"],
        "primary_ratio_to_sqrtW": pri["ratio_to_sqrtW"],
        "primary_ratio_to_sqrtR": pri["ratio_to_sqrtR"],
        "primary_k_span_frac_of_r": pri["k_span_frac_of_r"],
        "primary_in_band_ok": pri["in_band_1p8_to_3p5_ok"],
        "control_p": ctl["p"],
        "control_r": ctl["r"],
        "control_lambda": ctl["lam"],
        "control_curve_ok": ctl["curve_ok"],
        "control_exact_recovered": ctl["exact_recovered"],
        "control_mean_total_steps": ctl["mean_total_steps"],
        "control_ratio_to_sqrtW": ctl["ratio_to_sqrtW"],
        "control_ratio_to_sqrtR": ctl["ratio_to_sqrtR"],
        "control_in_band_ok": ctl["in_band_1p8_to_3p5_ok"],
        "order_ratio_primary_over_control": round(pri["r"] / ctl["r"], 4),
        "hypothesis_verdict": "verified" if ok else "falsified",
        "no_general_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print(
        "| Curve (y^2=x^3+7) | p | r | lambda | Exact | Mean EC steps (walk+relaunch) | Steps/sqrt(W) | Steps/sqrt(r) | k-span/r | In [1.8,3.5] |",
        file=sys.stderr,
    )
    print(
        "|---|---:|---:|---:|---|---:|---:|---:|---:|---|",
        file=sys.stderr,
    )
    print(
        f"| Primary (26-bit) | {pri['p']} | {pri['r']} | {pri['lam']} | {pri['exact_recovered']}/{N_TARGETS} | "
        f"{pri['mean_total_steps']:.2f} ({pri['mean_walk_steps']:.1f}+{pri['mean_relaunch_steps']:.1f}) | "
        f"{pri['ratio_to_sqrtW']:.4f} | {pri['ratio_to_sqrtR']:.4f} | {pri['k_span_frac_of_r']:.3f} | {pri['in_band_1p8_to_3p5_ok']} |",
        file=sys.stderr,
    )
    print(
        f"| Control (22-bit) | {ctl['p']} | {ctl['r']} | {ctl['lam']} | {ctl['exact_recovered']}/{N_TARGETS} | "
        f"{ctl['mean_total_steps']:.2f} ({ctl['mean_walk_steps']:.1f}+{ctl['mean_relaunch_steps']:.1f}) | "
        f"{ctl['ratio_to_sqrtW']:.4f} | {ctl['ratio_to_sqrtR']:.4f} | {ctl['k_span_frac_of_r']:.3f} | {ctl['in_band_1p8_to_3p5_ok']} |",
        file=sys.stderr,
    )
    print(
        f"Completed T-9034 in {elapsed:.3f}s; primary={pri['ratio_to_sqrtW']:.4f}*sqrt(W) ({pri['ratio_to_sqrtR']:.4f}*sqrt(r)), "
        f"control={ctl['ratio_to_sqrtW']:.4f}*sqrt(W) ({ctl['ratio_to_sqrtR']:.4f}*sqrt(r)), verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

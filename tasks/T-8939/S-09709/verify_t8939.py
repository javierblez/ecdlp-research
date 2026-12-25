#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8939:
Negation-map equivalence-class Pollard kangaroo vs. standard 2-kangaroo
on centered interval k in [-32768, 32768] (W = 2^16 = 65536) over
certified prime-order curve E/F_1048783 : y^2 = x^3 + 7 (r = 1050337 > 2^20).
"""

import json
import math
import random
import sys
import time

SEED = 8939
P_MOD = 1048783
CURVE_A = 0
CURVE_B = 7
ORDER_R = 1050337
HALF_P = (P_MOD - 1) // 2

W_WIDTH = 65536
HALF_W = W_WIDTH // 2
SQRT_W = 256
DP_MASK = 15  # DP rate 1/16
N_TARGETS = 80
R_JUMPS = 32
TRAIL_CAP = 96  # 6x expected DP tail (16) to catch DP-free 4-/6-cycles
EQ_SCALES = (128, 1024, 1536, 2048, 3072)


def is_prime_trial(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    lim = math.isqrt(n)
    while d <= lim:
        if n % d == 0:
            return False
        d += 2
    return True


def is_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + CURVE_B)) % P_MOD == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P_MOD)


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P_MOD == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P_MOD) % P_MOD
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P_MOD) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def ec_double(pt):
    if pt is None:
        return None
    x1, y1 = pt
    if y1 == 0:
        return None
    lam = (3 * x1 * x1) * pow(2 * y1, -1, P_MOD) % P_MOD
    x3 = (lam * lam - 2 * x1) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    """Unreduced binary double-and-add (supports signed k; never reduces mod r)."""
    if pt is None or k == 0:
        return None
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    res = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur)
        cur = ec_double(cur)
        n >>= 1
    return res


def find_first_generator():
    assert P_MOD % 4 == 3
    exp = (P_MOD + 1) // 4
    for x in range(1, P_MOD):
        rhs = (x * x * x + CURVE_B) % P_MOD
        y = pow(rhs, exp, P_MOD)
        if (y * y) % P_MOD == rhs and y != 0:
            return (x, min(y, P_MOD - y))
    raise RuntimeError("No generator found")


def make_coprime_jump_table(mu: int, r_jumps: int, seed: int, gen, even_only: bool = False):
    jr = random.Random(seed)
    if even_only:
        hi = max(2 * r_jumps + 4, 2 * mu)
        pool = list(range(2, hi + 1, 2))
        js = sorted(jr.sample(pool, r_jumps))
        target_sum = mu * r_jumps
        for _ in range(5000):
            s = sum(js)
            if s == target_sum:
                break
            i = jr.randrange(r_jumps)
            delta = 2 if s < target_sum else -2
            cand = js[i] + delta
            if 2 <= cand <= hi and cand not in js:
                js[i] = cand
        js.sort()
        assert math.gcd(*js) == 2
    else:
        hi = max(r_jumps + 5, 2 * mu)
        js = sorted(jr.sample(range(1, hi), r_jumps))
        target_sum = mu * r_jumps
        for _ in range(5000):
            s = sum(js)
            if s == target_sum:
                break
            i = jr.randrange(r_jumps)
            delta = 1 if s < target_sum else -1
            cand = js[i] + delta
            if 1 <= cand < hi and cand not in js:
                js[i] = cand
        js.sort()
        assert math.gcd(*js) == 1
    pts = [ec_mul_unreduced(s, gen) for s in js]
    return js, pts


def canon(pt, sig: int, d: int):
    if pt is None:
        return None, sig, d
    if pt[1] > HALF_P:
        return (pt[0], P_MOD - pt[1]), -sig, -d
    return pt, sig, d


def signed_mod_r(val: int) -> int:
    v = val % ORDER_R
    if v > ORDER_R // 2:
        v -= ORDER_R
    return v


def run_standard_2k(gen, base_pt, targets, j_std, pts_std):
    """Standard centered 2-kangaroo (1 tame + 1 wild, directed positive jumps, DP 1/16)."""
    steps_list = []
    verified = 0
    for tidx, (k_true, target_q) in enumerate(targets):
        salt = (tidx + 1) * 0x517CC1B7
        t_pt, t_d = base_pt, 0
        w_pt, w_d = ec_add(target_q, base_pt), 0
        dp = {}
        steps = 0
        k_rec = None
        while True:
            idx = ((((t_pt[0] ^ salt) * 2654435761) >> 16) & (R_JUMPS - 1)) if t_pt else 0
            t_pt = ec_add(t_pt, pts_std[idx])
            t_d += j_std[idx]
            steps += 1
            if t_pt is not None and (t_pt[0] & DP_MASK) == 0:
                if t_pt in dp and dp[t_pt][0] == 1:
                    k_rec = signed_mod_r(t_d - dp[t_pt][1])
                    break
                dp[t_pt] = (0, t_d)

            idx = ((((w_pt[0] ^ salt) * 2654435761) >> 16) & (R_JUMPS - 1)) if w_pt else 0
            w_pt = ec_add(w_pt, pts_std[idx])
            w_d += j_std[idx]
            steps += 1
            if w_pt is not None and (w_pt[0] & DP_MASK) == 0:
                if w_pt in dp and dp[w_pt][0] == 0:
                    k_rec = signed_mod_r(dp[w_pt][1] - w_d)
                    break
                dp[w_pt] = (1, w_d)

        if k_rec == k_true and ec_mul_unreduced(k_rec, gen) == target_q:
            verified += 1
        steps_list.append(steps)
    return steps_list, verified


def run_negmap_eq_2k(gen, targets, j_eq, pts_eq, mu: int):
    """Galbraith-Ruprai equivalence-class 2-kangaroo under negation map (x,y)~(x,-y),
    canonical y <= (p-1)/2, 1-step lookahead to prevent 2-cycles, DP rate 1/16.
    """
    steps_list = []
    verified = 0
    dp_fruitless = 0
    cap_fruitless = 0
    lookahead_triggers = 0
    total_transitions = 0
    tame_wild_solves = 0
    wild_wild_solves = 0
    trials_with_fruitless = 0

    t0_pt = ec_mul_unreduced(1, gen)

    for tidx, (k_true, target_q) in enumerate(targets):
        salt = (tidx + 1) * 0x517CC1B7
        trng = random.Random(SEED * 1000 + mu * 10 + tidx)

        def h_idx(x: int) -> int:
            return (((x ^ salt) * 2654435761) >> 16) & (R_JUMPS - 1)

        def step_eq(pt, sig: int, d: int):
            nonlocal lookahead_triggers, total_transitions
            total_transitions += 1
            idx = h_idx(pt[0]) if pt is not None else 0
            nxt = ec_add(pt, pts_eq[idx])
            extra = 0
            # 1-step lookahead: if nxt would be negated and map back to the same jump idx,
            # that causes an immediate 2-cycle; advance idx by 1 mod R_JUMPS.
            if nxt is not None and nxt[1] > HALF_P and h_idx(nxt[0]) == idx:
                lookahead_triggers += 1
                idx = (idx + 1) & (R_JUMPS - 1)
                nxt = ec_add(pt, pts_eq[idx])
                extra = 1
            nc, sc, dc = canon(nxt, sig, d + j_eq[idx])
            return nc, sc, dc, 1 + extra

        t_pt, t_sig, t_d = canon(t0_pt, 0, 1)
        w_pt, w_sig, w_d = canon(target_q, 1, 0)
        dp = {}
        steps = 0
        t_trail = 0
        w_trail = 0
        trial_fc = 0
        k_rec = None

        while True:
            t_pt, t_sig, t_d, cost = step_eq(t_pt, t_sig, t_d)
            steps += cost
            t_trail += 1
            if t_pt is not None and (t_pt[0] & DP_MASK) == 0:
                t_trail = 0
                if t_pt in dp:
                    s0, d0 = dp[t_pt]
                    ds = t_sig - s0
                    if ds != 0:
                        k_rec = signed_mod_r((d0 - t_d) * pow(ds, -1, ORDER_R))
                        tame_wild_solves += 1
                        break
                    dp_fruitless += 1
                    trial_fc += 1
                    off = trng.randint(-HALF_W // 2, HALF_W // 2) or 1
                    t_pt, t_sig, t_d = canon(ec_mul_unreduced(off, gen), 0, off)
                else:
                    dp[t_pt] = (t_sig, t_d)
            elif t_trail >= TRAIL_CAP:
                cap_fruitless += 1
                trial_fc += 1
                t_trail = 0
                off = trng.randint(-HALF_W // 2, HALF_W // 2) or 1
                t_pt, t_sig, t_d = canon(ec_mul_unreduced(off, gen), 0, off)

            w_pt, w_sig, w_d, cost = step_eq(w_pt, w_sig, w_d)
            steps += cost
            w_trail += 1
            if w_pt is not None and (w_pt[0] & DP_MASK) == 0:
                w_trail = 0
                if w_pt in dp:
                    s0, d0 = dp[w_pt]
                    ds = w_sig - s0
                    if ds != 0:
                        k_rec = signed_mod_r((d0 - w_d) * pow(ds, -1, ORDER_R))
                        if s0 == 0:
                            tame_wild_solves += 1
                        else:
                            wild_wild_solves += 1
                        break
                    dp_fruitless += 1
                    trial_fc += 1
                    off = trng.randint(-HALF_W // 2, HALF_W // 2)
                    w_pt, w_sig, w_d = canon(ec_add(target_q, ec_mul_unreduced(off, gen)), 1, off)
                else:
                    dp[w_pt] = (w_sig, w_d)
            elif w_trail >= TRAIL_CAP:
                cap_fruitless += 1
                trial_fc += 1
                w_trail = 0
                off = trng.randint(-HALF_W // 2, HALF_W // 2)
                w_pt, w_sig, w_d = canon(ec_add(target_q, ec_mul_unreduced(off, gen)), 1, off)

        if trial_fc > 0:
            trials_with_fruitless += 1
        if k_rec == k_true and ec_mul_unreduced(k_rec, gen) == target_q:
            verified += 1
        steps_list.append(steps)

    return {
        "steps_list": steps_list,
        "verified": verified,
        "dp_fruitless": dp_fruitless,
        "cap_fruitless": cap_fruitless,
        "total_fruitless": dp_fruitless + cap_fruitless,
        "trials_with_fruitless": trials_with_fruitless,
        "lookahead_triggers": lookahead_triggers,
        "total_transitions": total_transitions,
        "tame_wild_solves": tame_wild_solves,
        "wild_wild_solves": wild_wild_solves,
    }


def run_gpr_4k_directed(gen, targets, j_even, pts_even):
    """Constructive reference: Galbraith-Ruprai (2010) directed 4-kangaroo in G
    (2 tame at 0.28*W / 0.28*W+1, 2 wild at +Q / -Q, even jumps, DP 1/16).
    """
    tame_off = int(round(0.28 * W_WIDTH))
    if tame_off % 2 != 0:
        tame_off += 1
    t0_pt = ec_mul_unreduced(tame_off, gen)
    t1_pt = ec_mul_unreduced(tame_off + 1, gen)
    steps_list = []
    verified = 0

    for tidx, (k_true, target_q) in enumerate(targets):
        salt = (tidx + 1) * 0x517CC1B7
        # 4 kangaroos: (pt, sig, d) where pt = [sig*k + d]G
        kangs = [
            [t0_pt, 0, tame_off],
            [t1_pt, 0, tame_off + 1],
            [target_q, 1, 0],
            [ec_neg(target_q), -1, 0],
        ]
        dp = {}
        steps = 0
        k_rec = None
        while k_rec is None:
            for st in kangs:
                pt, sig, d = st
                idx = ((((pt[0] ^ salt) * 2654435761) >> 16) & (R_JUMPS - 1)) if pt else 0
                pt = ec_add(pt, pts_even[idx])
                d += j_even[idx]
                st[0], st[2] = pt, d
                steps += 1
                if pt is not None and (pt[0] & DP_MASK) == 0:
                    if pt in dp:
                        s0, d0 = dp[pt]
                        ds = sig - s0
                        if ds != 0:
                            k_rec = signed_mod_r((d0 - d) * pow(ds, -1, ORDER_R))
                            break
                    else:
                        dp[pt] = (sig, d)
        if k_rec == k_true and ec_mul_unreduced(k_rec, gen) == target_q:
            verified += 1
        steps_list.append(steps)
    return steps_list, verified


def mean_se(vals):
    n = len(vals)
    m = sum(vals) / n
    var = sum((v - m) ** 2 for v in vals) / (n - 1)
    return m, math.sqrt(var / n)


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime_trial(P_MOD)
    r_prime = is_prime_trial(ORDER_R)
    r_gt_2_20 = ORDER_R > (1 << 20)
    hasse_ok = abs(P_MOD + 1 - ORDER_R) <= 2 * math.isqrt(P_MOD)
    # Hasse uniqueness: no other multiple of r in [p+1-2*sqrt(p), p+1+2*sqrt(p)]
    hasse_unique = (4 * math.isqrt(P_MOD) < ORDER_R)

    gen = find_first_generator()
    gen_on = is_on_curve(gen)
    r_gen_inf = (ec_mul_unreduced(ORDER_R, gen) is None)
    rm1_gen_neg = (ec_mul_unreduced(ORDER_R - 1, gen) == ec_neg(gen))

    curve_certified = (
        p_prime
        and r_prime
        and r_gt_2_20
        and hasse_ok
        and hasse_unique
        and gen_on
        and r_gen_inf
        and rm1_gen_neg
    )
    if not curve_certified:
        violations += 1

    # 80 identical seeded targets k in [-32768, 32768] (nonzero so Q != O).
    rng = random.Random(SEED)
    targets = []
    while len(targets) < N_TARGETS:
        k = rng.randint(-HALF_W, HALF_W)
        if k == 0:
            continue
        q_pt = ec_mul_unreduced(k, gen)
        if not is_on_curve(q_pt) or q_pt is None:
            violations += 1
        targets.append((k, q_pt))

    base_pt = ec_mul_unreduced(HALF_W, gen)
    j_std, pts_std = make_coprime_jump_table(SQRT_W // 2, R_JUMPS, SEED + 101, gen)
    std_steps, std_ver = run_standard_2k(gen, base_pt, targets, j_std, pts_std)
    if std_ver != N_TARGETS:
        violations += 1
    std_mean, std_se = mean_se(std_steps)
    std_ratio = std_mean / SQRT_W
    std_se_ratio = std_se / SQRT_W

    # Equivalence-class negation-map kangaroo across jump scales.
    eq_results = {}
    best_eq_mu = None
    best_eq_mean = float("inf")
    for mu in EQ_SCALES:
        j_eq, pts_eq = make_coprime_jump_table(mu, R_JUMPS, SEED + 2000 + mu, gen)
        info = run_negmap_eq_2k(gen, targets, j_eq, pts_eq, mu)
        if info["verified"] != N_TARGETS:
            violations += 1
        m, se = mean_se(info["steps_list"])
        info["mean_steps"] = m
        info["se_steps"] = se
        info["ratio"] = m / SQRT_W
        info["se_ratio"] = se / SQRT_W
        info["speedup_pct"] = (1.0 - m / std_mean) * 100.0
        eq_results[mu] = info
        if m < best_eq_mean:
            best_eq_mean = m
            best_eq_mu = mu

    # Constructive reference: GPR 4-kangaroo directed walk in G (even jumps mean 128).
    j_gpr4, pts_gpr4 = make_coprime_jump_table(SQRT_W // 2, R_JUMPS, SEED + 500, gen, even_only=True)
    gpr4_steps, gpr4_ver = run_gpr_4k_directed(gen, targets, j_gpr4, pts_gpr4)
    if gpr4_ver != N_TARGETS:
        violations += 1
    gpr4_mean, gpr4_se = mean_se(gpr4_steps)
    gpr4_ratio = gpr4_mean / SQRT_W
    gpr4_se_ratio = gpr4_se / SQRT_W
    gpr4_speedup_pct = (1.0 - gpr4_mean / std_mean) * 100.0

    best_info = eq_results[best_eq_mu]
    best_speedup_pct = best_info["speedup_pct"]
    any_eq_meets_20pct = any(eq_results[mu]["speedup_pct"] >= 20.0 for mu in EQ_SCALES)
    best_eq_below_1p60 = (best_info["ratio"] <= 1.60)
    hypothesis_supported = any_eq_meets_20pct and (violations == 0)

    print(
        "| method | mu | verified | mean_steps | steps/sqrtW | se/sqrtW | "
        "speedup_vs_std | fruitless_events | trials_w_fruitless |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| standard_2k | 128 | {std_ver}/{N_TARGETS} | {std_mean:.2f} | "
        f"{std_ratio:.4f} | {std_se_ratio:.4f} | +0.00% | 0 | 0/80 |",
        file=sys.stderr,
    )
    for mu in EQ_SCALES:
        info = eq_results[mu]
        print(
            f"| negmap_eq_2k | {mu} | {info['verified']}/{N_TARGETS} | "
            f"{info['mean_steps']:.2f} | {info['ratio']:.4f} | {info['se_ratio']:.4f} | "
            f"{info['speedup_pct']:+.2f}% | {info['total_fruitless']} | "
            f"{info['trials_with_fruitless']}/80 |",
            file=sys.stderr,
        )
    print(
        f"| gpr_4k_directed_ref | 128 | {gpr4_ver}/{N_TARGETS} | {gpr4_mean:.2f} | "
        f"{gpr4_ratio:.4f} | {gpr4_se_ratio:.4f} | {gpr4_speedup_pct:+.2f}% | 0 | 0/80 |",
        file=sys.stderr,
    )

    out = {
        "task_id": "T-8939",
        "seed": SEED,
        "p": P_MOD,
        "a": CURVE_A,
        "b": CURVE_B,
        "r": ORDER_R,
        "gen_x": gen[0],
        "gen_y": gen[1],
        "curve_certified": curve_certified,
        "w_width": W_WIDTH,
        "sqrt_w": SQRT_W,
        "dp_denom": DP_MASK + 1,
        "n_targets": N_TARGETS,
        "r_jumps": R_JUMPS,
        "std_2k_verified": std_ver,
        "std_2k_mean_steps": round(std_mean, 4),
        "std_2k_ratio_sqrt_w": round(std_ratio, 6),
        "std_2k_se_ratio": round(std_se_ratio, 6),
        "std_2k_fruitless_events": 0,
        "best_eq_mu": best_eq_mu,
        "best_eq_verified": best_info["verified"],
        "best_eq_mean_steps": round(best_info["mean_steps"], 4),
        "best_eq_ratio_sqrt_w": round(best_info["ratio"], 6),
        "best_eq_se_ratio": round(best_info["se_ratio"], 6),
        "best_eq_speedup_pct": round(best_speedup_pct, 4),
        "best_eq_total_fruitless": best_info["total_fruitless"],
        "best_eq_dp_fruitless": best_info["dp_fruitless"],
        "best_eq_cap_fruitless": best_info["cap_fruitless"],
        "best_eq_fruitless_trial_rate": round(best_info["trials_with_fruitless"] / N_TARGETS, 6),
        "best_eq_fruitless_per_trial": round(best_info["total_fruitless"] / N_TARGETS, 6),
        "best_eq_lookahead_rate": round(
            best_info["lookahead_triggers"] / best_info["total_transitions"], 6
        ),
        "best_eq_tame_wild_solves": best_info["tame_wild_solves"],
        "best_eq_wild_wild_solves": best_info["wild_wild_solves"],
        "gpr4_ref_verified": gpr4_ver,
        "gpr4_ref_mean_steps": round(gpr4_mean, 4),
        "gpr4_ref_ratio_sqrt_w": round(gpr4_ratio, 6),
        "gpr4_ref_se_ratio": round(gpr4_se_ratio, 6),
        "gpr4_ref_speedup_pct": round(gpr4_speedup_pct, 4),
        "any_eq_meets_20pct_reduction": any_eq_meets_20pct,
        "best_eq_ratio_le_1p60": best_eq_below_1p60,
        "all_arms_80_of_80_verified": (
            std_ver == N_TARGETS
            and gpr4_ver == N_TARGETS
            and all(eq_results[mu]["verified"] == N_TARGETS for mu in EQ_SCALES)
        ),
        "hypothesis_verdict": "verified" if hypothesis_supported else "falsified",
        "no_security_claim": True,
        "violations": violations,
    }

    for mu in EQ_SCALES:
        info = eq_results[mu]
        out.update({
            f"eq_mu{mu}_verified": info["verified"],
            f"eq_mu{mu}_ratio_sqrt_w": round(info["ratio"], 6),
            f"eq_mu{mu}_se_ratio": round(info["se_ratio"], 6),
            f"eq_mu{mu}_speedup_pct": round(info["speedup_pct"], 4),
            f"eq_mu{mu}_total_fruitless": info["total_fruitless"],
            f"eq_mu{mu}_trials_with_fruitless": info["trials_with_fruitless"],
        })

    elapsed = time.perf_counter() - t0
    print(
        f"[T-8939] curve_certified={curve_certified} std={std_ratio:.4f} "
        f"best_eq(mu={best_eq_mu})={best_info['ratio']:.4f} ({best_speedup_pct:+.2f}%) "
        f"gpr4_ref={gpr4_ratio:.4f} ({gpr4_speedup_pct:+.2f}%) "
        f"verdict={out['hypothesis_verdict']} violations={violations} elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

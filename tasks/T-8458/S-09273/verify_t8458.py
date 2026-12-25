#!/usr/bin/env python3
"""
T-8458 Verifier: Pollard Kangaroo Jump Mean Comparison (mu = 2*sqrt(W) = 2048 vs
mu = sqrt(W)/2 = 512) at W = 2^20 on Inline 40-Bit Curve E: y^2 = x^3 + 2 (mod p)
with 32-Entry Power-of-Two Multiset Jump Table (pure Python stdlib, deterministic).

Domain parameters (all inline):
  - p = 1099511626771 (40-bit prime), a = 0, b = 2
  - r = 1099510182553 (40-bit prime), G = (4, 1034432963889)
  - W = 2^20 = 1048576, sqrt(W) = 1024, d = 5 trailing-zero x DP, cap = 12*sqrt(W) = 12288
  - 32-entry multiset table: [1] + [2*mu]*15 + (16 powers of two summing to 2*mu - 1)
    => exact sum = 32*mu, exact mean = mu.
"""

import hashlib
import json
import math

P = 1099511626771
A = 0
B = 2
R = 1099510182553
G = (4, 1034432963889)

W = 1 << 20
SQW = 1024
D_BITS = max(1, int(math.floor(math.log2(SQW))) - 5)  # = 5
DP_MASK = (1 << D_BITS) - 1  # = 31
CAP = 12 * SQW  # = 12288

N_TRIALS_PRIMARY = 120
N_TRIALS_SENS = 80
N_TRIALS_UNSALTED = 40
SEED_TAG = b"T-8458-kangaroo-jump-mean-v1"


def is_prime_64(m):
    if m < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if m == sp:
            return True
        if m % sp == 0:
            return False
    d = m - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % m == 0:
            continue
        x = pow(a, d, m)
        if x == 1 or x == m - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % m
            if x == m - 1:
                break
        else:
            return False
    return True


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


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
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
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


def is_power_of_two(v):
    return v > 0 and (v & (v - 1)) == 0


def make_jump_table(mu, split_mode="largest"):
    """
    Construct the exact 32-entry power-of-two multiset table:
      - one entry equal to 1
      - fifteen entries equal to 2 * mu
      - sixteen powers of two summing to 2 * mu - 1
    Exact length = 32, exact sum = 32 * mu, exact mean = mu.
    """
    target = 2 * mu - 1
    pows = [1 << i for i in range(target.bit_length()) if (target >> i) & 1]
    while len(pows) < 16:
        pows.sort()
        if split_mode == "largest":
            v = pows.pop()
        else:
            idx = next(i for i, x in enumerate(pows) if x >= 2)
            v = pows.pop(idx)
        pows.append(v // 2)
        pows.append(v // 2)
    pows.sort()
    table = [1] + [2 * mu] * 15 + pows
    return table, pows


def generate_targets(n_trials, tag):
    out = []
    for t in range(n_trials):
        h = hashlib.sha256(tag + t.to_bytes(8, "big")).digest()
        out.append(int.from_bytes(h[:8], "big") % W)
    return out


def run_kangaroo_trial(tame_start, Q, k_true, jumps, jump_pts, idx_fn):
    """
    Alternating tame-and-wild DP kangaroo:
      - Tame starts at [W]G (dist = W); Wild starts at Q = [k]G (dist = 0).
      - Trailing-zero x DP: (x & 31) == 0.
      - Cap = 12 * sqrt(W) = 12288 total steps (combined tame + wild).
    Returns (steps, solved, verified_ok, dp_collision_x).
    """
    t_pt, t_dist = tame_start, W
    w_pt, w_dist = Q, 0
    dps = {}
    steps = 0

    if t_pt is not None and (t_pt[0] & DP_MASK) == 0:
        dps[t_pt[0]] = (0, t_dist, t_pt[1])
    if w_pt is not None and (w_pt[0] & DP_MASK) == 0:
        prev = dps.get(w_pt[0])
        if prev is not None and prev[0] == 0 and prev[2] == w_pt[1]:
            cand = prev[1] - w_dist
            if 0 <= cand < W and ec_mul_unreduced(cand, G) == Q:
                return 0, True, (cand == k_true), w_pt[0]
        dps[w_pt[0]] = (1, w_dist, w_pt[1])

    while steps < CAP:
        # Tame step
        idx = idx_fn(t_pt[0])
        t_pt = ec_add(t_pt, jump_pts[idx])
        t_dist += jumps[idx]
        steps += 1
        if t_pt is not None and (t_pt[0] & DP_MASK) == 0:
            prev = dps.get(t_pt[0])
            if prev is not None and prev[0] == 1 and prev[2] == t_pt[1]:
                cand = t_dist - prev[1]
                if 0 <= cand < W and ec_mul_unreduced(cand, G) == Q:
                    return steps, True, (cand == k_true), t_pt[0]
            dps[t_pt[0]] = (0, t_dist, t_pt[1])
        if steps >= CAP:
            break

        # Wild step
        idx = idx_fn(w_pt[0])
        w_pt = ec_add(w_pt, jump_pts[idx])
        w_dist += jumps[idx]
        steps += 1
        if w_pt is not None and (w_pt[0] & DP_MASK) == 0:
            prev = dps.get(w_pt[0])
            if prev is not None and prev[0] == 0 and prev[2] == w_pt[1]:
                cand = prev[1] - w_dist
                if 0 <= cand < W and ec_mul_unreduced(cand, G) == Q:
                    return steps, True, (cand == k_true), w_pt[0]
            dps[w_pt[0]] = (1, w_dist, w_pt[1])

    return CAP, False, True, None


def run_arm(mu, targets, Q_list, tame_start, split_mode="largest", salted=True, fixed_fn=None):
    jumps, pows = make_jump_table(mu, split_mode)
    table_ok = (
        len(jumps) == 32
        and jumps[0] == 1
        and jumps[1:16] == [2 * mu] * 15
        and len(pows) == 16
        and sum(pows) == 2 * mu - 1
        and all(is_power_of_two(v) for v in pows)
        and sum(jumps) == 32 * mu
    )
    jump_pts = [ec_mul_unreduced(s, G) for s in jumps]

    steps_list = []
    solved = 0
    capped = 0
    verified_ok = 0
    bad_verif = 0
    coll_dps = set()

    for t, (k_true, Q) in enumerate(zip(targets, Q_list)):
        if salted:
            mult = (0x9E3779B97F4A7C15 + t * 0xBF58476D1CE4E5B9) | 1
            idx_fn = lambda x, m=mult: (((x * m) >> 32) ^ (x >> 5)) & 31
        else:
            idx_fn = fixed_fn
        st, is_sol, ok_v, cdp = run_kangaroo_trial(tame_start, Q, k_true, jumps, jump_pts, idx_fn)
        steps_list.append(st)
        if is_sol:
            solved += 1
            if ok_v:
                verified_ok += 1
            else:
                bad_verif += 1
            if cdp is not None:
                coll_dps.add(cdp)
        else:
            capped += 1

    mean_norm = sum(steps_list) / (len(steps_list) * SQW)
    var_norm = sum((s / SQW - mean_norm) ** 2 for s in steps_list) / max(1, len(steps_list) - 1)
    se_norm = math.sqrt(var_norm / len(steps_list))
    return {
        "table_ok": table_ok,
        "steps_list": steps_list,
        "solved": solved,
        "capped": capped,
        "verified_ok": verified_ok,
        "bad_verif": bad_verif,
        "mean_norm": mean_norm,
        "se_norm": se_norm,
        "distinct_coll_dps": len(coll_dps),
    }


def main():
    violations = 0

    # 1. Certify inline 40-bit curve E: y^2 = x^3 + 2 mod p
    p_prime = is_prime_64(P)
    r_prime = is_prime_64(R)
    hasse_ok = abs(R - (P + 1)) <= 2 * math.isqrt(P)
    g_on = on_curve(G)
    rG_is_O = (ec_mul_unreduced(R, G) is None)
    rm1G_is_negG = (ec_mul_unreduced(R - 1, G) == ec_neg(G))
    for ok in (p_prime, r_prime, hasse_ok, g_on, rG_is_O, rm1G_is_negG):
        if not ok:
            violations += 1

    tame_start = ec_mul_unreduced(W, G)
    targets_120 = generate_targets(N_TRIALS_PRIMARY, SEED_TAG + b"-k")
    Q_120 = [ec_mul_unreduced(k, G) for k in targets_120]

    # 2. Primary independent-walk benchmark (120 trials/setting, largest-split table)
    arm_512 = run_arm(512, targets_120, Q_120, tame_start, split_mode="largest", salted=True)
    arm_724 = run_arm(724, targets_120, Q_120, tame_start, split_mode="largest", salted=True)
    arm_2048 = run_arm(2048, targets_120, Q_120, tame_start, split_mode="largest", salted=True)

    # 3. Sensitivity benchmark (80 trials/setting, smallest-split table)
    targets_80 = targets_120[:N_TRIALS_SENS]
    Q_80 = Q_120[:N_TRIALS_SENS]
    sens_512 = run_arm(512, targets_80, Q_80, tame_start, split_mode="smallest", salted=True)
    sens_2048 = run_arm(2048, targets_80, Q_80, tame_start, split_mode="smallest", salted=True)

    for arm in (arm_512, arm_724, arm_2048, sens_512, sens_2048):
        if not arm["table_ok"] or arm["bad_verif"] != 0:
            violations += 1

    # Paired difference CI (mu=2048 minus mu=512 on primary 120 paired targets)
    diffs = [(s2 - s1) / SQW for s1, s2 in zip(arm_512["steps_list"], arm_2048["steps_list"])]
    mean_diff = sum(diffs) / len(diffs)
    se_diff = math.sqrt(sum((d - mean_diff) ** 2 for d in diffs) / (len(diffs) - 1) / len(diffs))
    ci95_diff_lo = mean_diff - 1.96 * se_diff
    ci95_diff_hi = mean_diff + 1.96 * se_diff

    primary_ratio = arm_2048["mean_norm"] / arm_512["mean_norm"]
    sens_ratio = sens_2048["mean_norm"] / sens_512["mean_norm"]

    # 4. Unsalted fixed-hash diagnostic (40 trials x 4 hashes): demonstrates single-trunk coalescence
    targets_40 = targets_120[:N_TRIALS_UNSALTED]
    Q_40 = Q_120[:N_TRIALS_UNSALTED]
    unsalted_hashes = [
        ("x_and_31", lambda x: x & 31),
        ("x_shr5", lambda x: (x >> 5) & 31),
        ("x_shr10", lambda x: (x >> 10) & 31),
        ("x_shr15", lambda x: (x >> 15) & 31),
    ]
    unsalted_ratios = {}
    unsalted_distinct_dps = {}
    for hname, hfn in unsalted_hashes:
        u512 = run_arm(512, targets_40, Q_40, tame_start, split_mode="largest", salted=False, fixed_fn=hfn)
        u2048 = run_arm(2048, targets_40, Q_40, tame_start, split_mode="largest", salted=False, fixed_fn=hfn)
        if u512["bad_verif"] != 0 or u2048["bad_verif"] != 0:
            violations += 1
        unsalted_ratios[hname] = round(u2048["mean_norm"] / u512["mean_norm"], 4)
        unsalted_distinct_dps[hname] = u2048["distinct_coll_dps"]

    total_solved_verified = (
        arm_512["verified_ok"]
        + arm_724["verified_ok"]
        + arm_2048["verified_ok"]
        + sens_512["verified_ok"]
        + sens_2048["verified_ok"]
    )
    total_solved = (
        arm_512["solved"]
        + arm_724["solved"]
        + arm_2048["solved"]
        + sens_512["solved"]
        + sens_2048["solved"]
    )

    out = {
        "task": "T-8458",
        "p": P,
        "a": A,
        "b": B,
        "r": R,
        "gx": G[0],
        "gy": G[1],
        "p_is_prime": p_prime,
        "r_is_prime": r_prime,
        "hasse_ok": hasse_ok,
        "g_on_curve": g_on,
        "order_rG_is_O": rG_is_O,
        "order_rm1G_is_negG": rm1G_is_negG,
        "W": W,
        "sqrt_W": SQW,
        "dp_bits": D_BITS,
        "cap_steps": CAP,
        "n_trials_primary": N_TRIALS_PRIMARY,
        "mu512_solved": arm_512["solved"],
        "mu512_capped": arm_512["capped"],
        "mu512_mean_S_over_sqrtW": round(arm_512["mean_norm"], 4),
        "mu512_se": round(arm_512["se_norm"], 4),
        "mu724_solved": arm_724["solved"],
        "mu724_capped": arm_724["capped"],
        "mu724_mean_S_over_sqrtW": round(arm_724["mean_norm"], 4),
        "mu2048_solved": arm_2048["solved"],
        "mu2048_capped": arm_2048["capped"],
        "mu2048_mean_S_over_sqrtW": round(arm_2048["mean_norm"], 4),
        "mu2048_se": round(arm_2048["se_norm"], 4),
        "ratio_overtuned_over_optimal": round(primary_ratio, 4),
        "paired_diff_2048_minus_512": round(mean_diff, 4),
        "paired_diff_ci95_lo": round(ci95_diff_lo, 4),
        "paired_diff_ci95_hi": round(ci95_diff_hi, 4),
        "sens_n_trials": N_TRIALS_SENS,
        "sens_mu512_mean": round(sens_512["mean_norm"], 4),
        "sens_mu2048_mean": round(sens_2048["mean_norm"], 4),
        "sens_ratio_overtuned_over_optimal": round(sens_ratio, 4),
        "unsalted_ratio_x_and_31": unsalted_ratios["x_and_31"],
        "unsalted_ratio_x_shr5": unsalted_ratios["x_shr5"],
        "unsalted_ratio_x_shr10": unsalted_ratios["x_shr10"],
        "unsalted_ratio_x_shr15": unsalted_ratios["x_shr15"],
        "unsalted_distinct_dps_2048_x_and_31": unsalted_distinct_dps["x_and_31"],
        "unsalted_distinct_dps_2048_x_shr5": unsalted_distinct_dps["x_shr5"],
        "salted_distinct_dps_2048": arm_2048["distinct_coll_dps"],
        "total_solved": total_solved,
        "total_solved_verified": total_solved_verified,
        "violations": violations,
        "ratio_below_1": (primary_ratio < 1.0),
        "hypothesis_refuted": (violations == 0 and primary_ratio > 1.0 and ci95_diff_lo > 0.0 and sens_ratio > 1.0),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

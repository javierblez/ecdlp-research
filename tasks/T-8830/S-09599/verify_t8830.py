#!/usr/bin/env python3
r"""Pure-stdlib deterministic benchmark for T-8830:
Pollard kangaroo mean-jump tuning (optimal s_bar / sqrt(W) ratio) for
4-kangaroo (2-tame / 2-wild) interval ECDLP on W = 2^16 = 65536.

Curve (certified inline):
  E / F_1048783 : y^2 = x^3 + 7, prime order r = 1050337 (> 2^20), G = (1, 490740).

Evaluates c in {0.25, 0.50, 0.75, 1.00} (exact mean jump s_bar = c * sqrt(W) in
{64, 128, 192, 256} across 16 distinct random jump sizes, DP mask (x & 15) == 0,
jump selector (x >> 4) & 15) across 100 identical deterministic uniform targets
k in [0, 65535] (seed = 8830) using real affine elliptic-curve group additions:
  1. Primary: Galbraith-Pollard-Ruprai (GPR 2010) 4-kangaroo (2 tame at
     0.28*W and 0.28*W+1, 2 wild at +-(Q - (W/2)G), even jumps): tests
     c = 0.50 strict optimality over c in {0.25, 1.00} and [1.60, 2.15]*sqrt(W).
  2. Contrast: Standard van Oorschot-Wiener (vOW 1999) non-negation 2-tame/2-wild
     (both parity-separated even-jump and unconstrained random-jump variants) on
     the exact same 100 targets, illustrating the vOW c_opt = m/4 = 1.00 law.

Verifies Q == [k_rec]G (unreduced) on 100% of solves (1,200/1,200) and emits
flat, deterministic, timing-free scalar ECDLP_RESULT_JSON. Finite constant-factor
tuning benchmark only; no o(sqrt(r)) or cryptographic security claim.
"""

import json
import math
import random
import sys
import time

P_MOD = 1048783
A_COEF = 0
B_COEF = 7
R_ORD = 1050337
G_PT = (1, 490740)

W = 65536
SQRT_W = 256
DP_MASK = 15  # 2^4 - 1 => 1/16 distinguished-point rate
SEED = 8830
NUM_TARGETS = 100
C_VALUES = (0.25, 0.50, 0.75, 1.00)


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


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < P_MOD and 0 <= y < P_MOD and (y * y - (x * x * x + A_COEF * x + B_COEF)) % P_MOD == 0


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
        lam = (3 * x1 * x1 + A_COEF) * pow((2 * y1) % P_MOD, -1, P_MOD) % P_MOD
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P_MOD, -1, P_MOD) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    """Unreduced binary double-and-add scalar multiplication (never reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(pt))
    res = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        n >>= 1
    return res


def batch_add_affine(pts, jump_pts):
    """Exact affine elliptic-curve additions using Montgomery simultaneous inversion."""
    n = len(pts)
    denoms = []
    special = [False] * n
    for i in range(n):
        p1 = pts[i]
        p2 = jump_pts[i]
        if p1 is None or p2 is None or p1[0] == p2[0]:
            special[i] = True
            denoms.append(1)
        else:
            denoms.append((p2[0] - p1[0]) % P_MOD)

    pref = [1] * n
    acc = 1
    for i in range(n):
        pref[i] = acc
        acc = (acc * denoms[i]) % P_MOD
    inv_acc = pow(acc, -1, P_MOD)
    invs = [0] * n
    for i in range(n - 1, -1, -1):
        invs[i] = (inv_acc * pref[i]) % P_MOD
        inv_acc = (inv_acc * denoms[i]) % P_MOD

    out = []
    for i in range(n):
        if special[i]:
            out.append(ec_add(pts[i], jump_pts[i]))
        else:
            x1, y1 = pts[i]
            x2, y2 = jump_pts[i]
            lam = ((y2 - y1) * invs[i]) % P_MOD
            x3 = (lam * lam - x1 - x2) % P_MOD
            y3 = (lam * (x1 - x3) - y1) % P_MOD
            out.append((x3, y3))
    return out


def build_exact_mean_jumps(target_mean_int: int, rng: random.Random, even_only: bool):
    """Generate 16 distinct positive random jump sizes with exact mean == target_mean_int."""
    k = 16
    target_sum = k * target_mean_int
    if even_only:
        half_m = target_mean_int // 2
        vals = sorted(rng.sample(range(1, 2 * half_m), k))
        diff = (target_sum // 2) - sum(vals)
        while diff != 0:
            idx = rng.randrange(k)
            step = 1 if diff > 0 else -1
            cand = vals[idx] + step
            if cand >= 1 and cand not in vals:
                vals[idx] = cand
                diff -= step
        jumps = [2 * v for v in vals]
    else:
        vals = sorted(rng.sample(range(1, 2 * target_mean_int), k))
        diff = target_sum - sum(vals)
        while diff != 0:
            idx = rng.randrange(k)
            step = 1 if diff > 0 else -1
            cand = vals[idx] + step
            if cand >= 1 and cand not in vals:
                vals[idx] = cand
                diff -= step
        jumps = vals
    assert len(jumps) == 16 and len(set(jumps)) == 16 and sum(jumps) == target_sum
    return jumps


def run_benchmark(mode: str, c: float, targets, target_pts, inv2_r: int):
    target_mean = int(round(c * SQRT_W))
    even_only = (mode in ("gpr4", "vow4_parity"))
    half_w = W // 2
    half_w_pt = ec_mul_unreduced(half_w, G_PT)
    t_gpr_off = int(round(0.28 * W)) & ~1
    t_gpr_pt0 = ec_mul_unreduced(t_gpr_off, G_PT)
    t_gpr_pt1 = ec_mul_unreduced(t_gpr_off + 1, G_PT)
    esc_s = 104730 if even_only else 104729
    esc_pt = ec_mul_unreduced(esc_s, G_PT)
    nu = max(1, target_mean // 2)
    nu_pt = ec_mul_unreduced(nu, G_PT)
    t_vow_p0 = half_w_pt
    t_vow_p1 = ec_add(half_w_pt, G_PT)
    t_vow_r1 = ec_add(half_w_pt, nu_pt)

    ratios = []
    solved = 0
    verified = 0
    dp_useful_cols = 0
    dp_same_herd_cols = 0
    dp_stored_total = 0

    for idx_t, (k_true, q_pt) in enumerate(zip(targets, target_pts)):
        j_rng = random.Random(8830000 + int(round(c * 100)) * 10000 + idx_t)
        jumps = build_exact_mean_jumps(target_mean, j_rng, even_only=even_only)
        jump_pts = [ec_mul_unreduced(s, G_PT) for s in jumps]

        if mode == "gpr4":
            qp = ec_add(q_pt, ec_neg(half_w_pt))
            pts = [t_gpr_pt0, t_gpr_pt1, qp, ec_neg(qp)]
            dists = [t_gpr_off, t_gpr_off + 1, 0, 0]
            kinds = [0, 0, 1, -1]  # 0=T, +1=W+, -1=W-
        elif mode == "vow4_parity":
            pts = [t_vow_p0, t_vow_p1, q_pt, ec_add(q_pt, G_PT)]
            dists = [half_w, half_w + 1, 0, 1]
            kinds = [0, 0, 1, 1]
        else:  # vow4_random
            pts = [t_vow_p0, t_vow_r1, q_pt, ec_add(q_pt, nu_pt)]
            dists = [half_w, half_w + nu, 0, nu]
            kinds = [0, 0, 1, 1]

        dp_table = {}
        steps = 0
        k_rec = None
        while k_rec is None and steps < 60000:
            j_idxs = [0 if pt is None else ((pt[0] >> 4) & 15) for pt in pts]
            pts = batch_add_affine(pts, [jump_pts[j] for j in j_idxs])
            for i in range(4):
                dists[i] += jumps[j_idxs[i]]
                steps += 1
                pt = pts[i]
                if pt is not None and (pt[0] & DP_MASK) == 0:
                    prev = dp_table.get(pt)
                    if prev is not None:
                        pk, pd = prev
                        ki = kinds[i]
                        if pk != ki:
                            dp_useful_cols += 1
                            if mode == "gpr4":
                                if pk == 0 and ki == 1:
                                    k_rec = (half_w + pd - dists[i]) % R_ORD
                                elif pk == 1 and ki == 0:
                                    k_rec = (half_w + dists[i] - pd) % R_ORD
                                elif pk == 0 and ki == -1:
                                    k_rec = (half_w + dists[i] - pd) % R_ORD
                                elif pk == -1 and ki == 0:
                                    k_rec = (half_w + pd - dists[i]) % R_ORD
                                else:
                                    diff = (dists[i] - pd) if ki == -1 else (pd - dists[i])
                                    k_rec = (half_w + diff * inv2_r) % R_ORD
                            else:
                                k_rec = ((dists[i] - pd) if ki == 0 else (pd - dists[i])) % R_ORD
                            break
                        else:
                            dp_same_herd_cols += 1
                            pts[i] = ec_add(pts[i], esc_pt)
                            dists[i] += esc_s
                            steps += 1
                    else:
                        dp_table[pt] = (kinds[i], dists[i])
                        dp_stored_total += 1

        if k_rec is not None:
            solved += 1
            if k_rec == k_true and ec_mul_unreduced(k_rec, G_PT) == q_pt:
                verified += 1
        ratios.append(steps / SQRT_W)

    n = len(ratios)
    mean_r = sum(ratios) / n
    rs = sorted(ratios)
    med_r = 0.5 * (rs[n // 2 - 1] + rs[n // 2]) if n % 2 == 0 else rs[n // 2]
    se_r = math.sqrt(sum((x - mean_r) ** 2 for x in ratios) / (n * (n - 1)))
    return {
        "solved": solved,
        "verified": verified,
        "mean": round(mean_r, 6),
        "median": round(med_r, 6),
        "se": round(se_r, 6),
        "dp_useful_cols": dp_useful_cols,
        "dp_same_herd_cols": dp_same_herd_cols,
        "dp_total_cols": dp_useful_cols + dp_same_herd_cols,
        "dp_stored_mean": round(dp_stored_total / n, 3),
    }


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime(P_MOD)
    r_prime = is_prime(R_ORD)
    p_gt_2p20 = (P_MOD > (1 << 20))
    r_gt_2p20 = (R_ORD > (1 << 20))
    g_on = on_curve(G_PT)
    ng_o = (ec_mul_unreduced(R_ORD, G_PT) is None)
    nm1g_neg = (ec_mul_unreduced(R_ORD - 1, G_PT) == ec_neg(G_PT))
    if not all([p_prime, r_prime, p_gt_2p20, r_gt_2p20, g_on, ng_o, nm1g_neg]):
        violations += 1

    inv2_r = pow(2, -1, R_ORD)
    rng = random.Random(SEED)
    targets = [rng.randrange(0, W) for _ in range(NUM_TARGETS)]
    target_pts = [ec_mul_unreduced(k, G_PT) for k in targets]

    out = {
        "task": "T-8830",
        "seed": SEED,
        "p": P_MOD,
        "a": A_COEF,
        "b": B_COEF,
        "r": R_ORD,
        "gx": G_PT[0],
        "gy": G_PT[1],
        "p_is_prime": p_prime,
        "r_is_prime": r_prime,
        "p_gt_2p20": p_gt_2p20,
        "r_gt_2p20": r_gt_2p20,
        "g_on_curve": g_on,
        "unreduced_rg_o": ng_o,
        "unreduced_rm1g_neg": nm1g_neg,
        "W": W,
        "sqrt_W": SQRT_W,
        "dp_mask": DP_MASK,
        "targets_per_c": NUM_TARGETS,
        "no_ecdlp_security_claim": True,
    }

    total_solves = 0
    total_verified = 0
    stats = {}

    for mode in ("gpr4", "vow4_parity", "vow4_random"):
        stats[mode] = {}
        for c in C_VALUES:
            c_tag = f"c{int(round(c * 100)):03d}"
            st = run_benchmark(mode, c, targets, target_pts, inv2_r)
            stats[mode][c_tag] = st
            total_solves += st["solved"]
            total_verified += st["verified"]
            if st["solved"] != NUM_TARGETS or st["verified"] != NUM_TARGETS:
                violations += 1
            out[f"{mode}_{c_tag}_mean"] = st["mean"]
            out[f"{mode}_{c_tag}_median"] = st["median"]
            out[f"{mode}_{c_tag}_se"] = st["se"]
            out[f"{mode}_{c_tag}_dp_cols"] = st["dp_total_cols"]
            out[f"{mode}_{c_tag}_same_herd"] = st["dp_same_herd_cols"]
            out[f"{mode}_{c_tag}_verified"] = st["verified"]

    gpr_c050_lt_c025 = stats["gpr4"]["c050"]["mean"] < stats["gpr4"]["c025"]["mean"]
    gpr_c050_lt_c100 = stats["gpr4"]["c050"]["mean"] < stats["gpr4"]["c100"]["mean"]
    gpr_c050_in_band = 1.60 <= stats["gpr4"]["c050"]["mean"] <= 2.15
    gpr_hypothesis_supported = gpr_c050_lt_c025 and gpr_c050_lt_c100 and gpr_c050_in_band

    vow_par_c100_lt_c050 = stats["vow4_parity"]["c100"]["mean"] < stats["vow4_parity"]["c050"]["mean"]
    vow_rnd_c100_lt_c050 = stats["vow4_random"]["c100"]["mean"] < stats["vow4_random"]["c050"]["mean"]

    out.update({
        "gpr4_c050_lt_c025": gpr_c050_lt_c025,
        "gpr4_c050_lt_c100": gpr_c050_lt_c100,
        "gpr4_c050_in_160_215": gpr_c050_in_band,
        "gpr4_hypothesis_supported": gpr_hypothesis_supported,
        "vow4_parity_c100_lt_c050": vow_par_c100_lt_c050,
        "vow4_random_c100_lt_c050": vow_rnd_c100_lt_c050,
        "total_solves": total_solves,
        "total_verified": total_verified,
        "violations": violations,
        "ok": (violations == 0 and total_verified == total_solves == 1200),
    })

    elapsed = time.perf_counter() - t0
    print(f"T-8830 benchmark completed in {elapsed:.3f}s (verified={total_verified}/{total_solves}, violations={violations})", file=sys.stderr)
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON: " + compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

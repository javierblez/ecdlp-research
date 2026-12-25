#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8848:
BSGS memory-time product M * E[T_giant] ~ r/2 and strict total-work optimality
at M = floor(sqrt(r/2)) across 300 identical seeded ECDLP targets.

Curve (certified inline):
  E / F_1000003 : y^2 = x^3 + 7, prime order r = 999007 in [2e5, 1.5e6],
  generator G = (2, 420807) (both p and r strictly 20-bit primes), certified via primality of p, r, G on curve,
  and unreduced [r]G = O, [r - 1]G = -G.

Sweeps all 4 required baby-step table sizes:
  M in {floor(r^(1/3)), floor(sqrt(r/2)), floor(sqrt(r)), floor(sqrt(2r))}
     = {99, 706, 999, 1413}
across 300 identical uniform random targets k in [1, r - 1] (seed = 8848) using
genuine affine elliptic-curve additions (Montgomery batch inversion across active
targets per giant-step round). Verifies Q = [k_rec]G (unreduced) and k_rec == k
on 100% of solves (1,200/1,200) and emits flat, timing-free ECDLP_RESULT_JSON.
"""

import json
import math
import random
import sys
import time

P_MOD = 1000003
A_COEF = 0
B_COEF = 7
R_ORD = 999007
G_PT = (2, 420807)

SEED = 8848
NUM_TARGETS = 300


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
    """Exact binary double-and-add WITHOUT reducing k modulo r."""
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


def batch_add_const(pts, step_pt):
    """Add fixed affine point step_pt to every point in pts via one modular inversion."""
    n = len(pts)
    if n == 0:
        return []
    sx, sy = step_pt
    denoms = [1] * n
    special = [False] * n
    for i, pt in enumerate(pts):
        if pt is None or pt[0] == sx:
            special[i] = True
        else:
            denoms[i] = (sx - pt[0]) % P_MOD

    pref = [1] * n
    acc = 1
    for i in range(n):
        pref[i] = acc
        acc = (acc * denoms[i]) % P_MOD
    inv_acc = pow(acc, -1, P_MOD)

    out = [None] * n
    for i in range(n - 1, -1, -1):
        inv_d = (inv_acc * pref[i]) % P_MOD
        inv_acc = (inv_acc * denoms[i]) % P_MOD
        if special[i]:
            out[i] = ec_add(pts[i], step_pt)
        else:
            x1, y1 = pts[i]
            lam = ((sy - y1) * inv_d) % P_MOD
            x3 = (lam * lam - x1 - sx) % P_MOD
            y3 = (lam * (x1 - x3) - y1) % P_MOD
            out[i] = (x3, y3)
    return out


def icbrt_floor(n: int) -> int:
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3 + 1)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid * mid * mid <= n:
            lo = mid
        else:
            hi = mid - 1
    return lo


def run_bsgs_regime(m_size: int, targets, target_pts):
    """Run deterministic BSGS with table size M across all targets using exact EC arithmetic."""
    # Build baby-step table {[j]G: j for 0 <= j < M} and giant step -[M]G
    baby = {}
    cur = None
    for j in range(m_size):
        baby[cur] = j
        cur = ec_add(cur, G_PT)
    neg_mg = ec_neg(cur)  # cur == [M]G

    n_t = len(targets)
    k_recs = [None] * n_t
    giant_steps = [0] * n_t
    active_ids = []
    active_pts = []

    # Check step 0 (0 giant-step additions)
    for idx, q_pt in enumerate(target_pts):
        j = baby.get(q_pt)
        if j is not None:
            k_recs[idx] = j
            giant_steps[idx] = 0
        else:
            active_ids.append(idx)
            active_pts.append(q_pt)

    step = 0
    max_giant = (R_ORD + m_size - 1) // m_size + 1
    while active_ids and step < max_giant:
        step += 1
        active_pts = batch_add_const(active_pts, neg_mg)
        next_ids = []
        next_pts = []
        for idx, pt in zip(active_ids, active_pts):
            j = baby.get(pt)
            if j is not None:
                k_recs[idx] = step * m_size + j
                giant_steps[idx] = step
            else:
                next_ids.append(idx)
                next_pts.append(pt)
        active_ids = next_ids
        active_pts = next_pts

    solved = 0
    verified = 0
    for idx, (k_true, q_pt) in enumerate(zip(targets, target_pts)):
        kr = k_recs[idx]
        if kr is not None:
            solved += 1
            if kr == k_true and ec_mul_unreduced(kr, G_PT) == q_pt:
                verified += 1

    mean_tg = sum(giant_steps) / n_t
    se_tg = math.sqrt(sum((t - mean_tg) ** 2 for t in giant_steps) / (n_t * (n_t - 1)))
    gs_sorted = sorted(giant_steps)
    med_tg = 0.5 * (gs_sorted[n_t // 2 - 1] + gs_sorted[n_t // 2]) if n_t % 2 == 0 else gs_sorted[n_t // 2]
    prod_over_r = (m_size * mean_tg) / R_ORD
    sqrt_r = math.sqrt(R_ORD)
    total_over_sqrtr = (m_size + mean_tg) / sqrt_r
    total_se_over_sqrtr = se_tg / sqrt_r

    # Exact population expectation over uniform k in [1, r - 1]
    q_full, rem = divmod(R_ORD, m_size)
    # sum_{k=0}^{r-1} floor(k/M) = M * q_full*(q_full-1)/2 + rem * q_full
    exact_pop_tg = (m_size * q_full * (q_full - 1) // 2 + rem * q_full) / (R_ORD - 1)

    return {
        "M": m_size,
        "solved": solved,
        "verified": verified,
        "mean_tg": round(mean_tg, 4),
        "median_tg": round(med_tg, 4),
        "se_tg": round(se_tg, 4),
        "exact_pop_tg": round(exact_pop_tg, 4),
        "prod_over_r": round(prod_over_r, 6),
        "total_over_sqrtr": round(total_over_sqrtr, 6),
        "total_se_over_sqrtr": round(total_se_over_sqrtr, 6),
        "prod_in_band": (0.46 <= prod_over_r <= 0.54),
    }


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime(P_MOD)
    r_prime = is_prime(R_ORD)
    r_in_range = (200_000 <= R_ORD <= 1_500_000)
    g_on = on_curve(G_PT)
    rg_o = (ec_mul_unreduced(R_ORD, G_PT) is None)
    rm1g_neg = (ec_mul_unreduced(R_ORD - 1, G_PT) == ec_neg(G_PT))
    if not all([p_prime, r_prime, r_in_range, g_on, rg_o, rm1g_neg]):
        violations += 1

    rng = random.Random(SEED)
    targets = [rng.randrange(1, R_ORD) for _ in range(NUM_TARGETS)]
    target_pts = [ec_mul_unreduced(k, G_PT) for k in targets]

    regimes = (
        ("m_cbrt", icbrt_floor(R_ORD)),
        ("m_sqrthalf", math.isqrt(R_ORD // 2)),
        ("m_sqrt", math.isqrt(R_ORD)),
        ("m_sqrt2", math.isqrt(2 * R_ORD)),
    )

    out = {
        "task": "T-8848",
        "seed": SEED,
        "p": P_MOD,
        "p_bits": P_MOD.bit_length(),
        "a": A_COEF,
        "b": B_COEF,
        "r": R_ORD,
        "gx": G_PT[0],
        "gy": G_PT[1],
        "p_is_prime": p_prime,
        "r_is_prime": r_prime,
        "r_in_range": r_in_range,
        "g_on_curve": g_on,
        "unreduced_rg_o": rg_o,
        "unreduced_rm1g_neg": rm1g_neg,
        "num_targets": NUM_TARGETS,
        "sqrt2_theory": round(math.sqrt(2.0), 6),
        "no_ecdlp_security_claim": True,
    }

    res_by_tag = {}
    total_solved = 0
    total_verified = 0
    all_in_band = True

    for tag, m_val in regimes:
        st = run_bsgs_regime(m_val, targets, target_pts)
        res_by_tag[tag] = st
        total_solved += st["solved"]
        total_verified += st["verified"]
        if st["solved"] != NUM_TARGETS or st["verified"] != NUM_TARGETS:
            violations += 1
        if not st["prod_in_band"]:
            all_in_band = False
        out[f"{tag}_M"] = st["M"]
        out[f"{tag}_solved"] = st["solved"]
        out[f"{tag}_verified"] = st["verified"]
        out[f"{tag}_mean_tg"] = st["mean_tg"]
        out[f"{tag}_median_tg"] = st["median_tg"]
        out[f"{tag}_se_tg"] = st["se_tg"]
        out[f"{tag}_exact_pop_tg"] = st["exact_pop_tg"]
        out[f"{tag}_prod_over_r"] = st["prod_over_r"]
        out[f"{tag}_prod_in_046_054"] = st["prod_in_band"]
        out[f"{tag}_total_over_sqrtr"] = st["total_over_sqrtr"]
        out[f"{tag}_total_se_over_sqrtr"] = st["total_se_over_sqrtr"]

    tot_half = res_by_tag["m_sqrthalf"]["total_over_sqrtr"]
    tot_cbrt = res_by_tag["m_cbrt"]["total_over_sqrtr"]
    tot_sqrt = res_by_tag["m_sqrt"]["total_over_sqrtr"]
    tot_sqrt2 = res_by_tag["m_sqrt2"]["total_over_sqrtr"]
    sqrthalf_strict_min = (tot_half < tot_cbrt and tot_half < tot_sqrt and tot_half < tot_sqrt2)
    hypothesis_verified = all_in_band and sqrthalf_strict_min

    out.update({
        "all_prod_in_046_054": all_in_band,
        "sqrthalf_strict_min": sqrthalf_strict_min,
        "sqrthalf_vs_sqrt_saving_pct": round(100.0 * (1.0 - tot_half / tot_sqrt), 4),
        "hypothesis_verified": hypothesis_verified,
        "total_solved": total_solved,
        "total_verified": total_verified,
        "violations": violations,
        "ok": (violations == 0 and total_verified == total_solved == 4 * NUM_TARGETS),
    })

    elapsed = time.perf_counter() - t0
    print(f"T-8848 completed in {elapsed:.3f}s (verified={total_verified}/{total_solved}, violations={violations})", file=sys.stderr)
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("ECDLP_RESULT_JSON: " + compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

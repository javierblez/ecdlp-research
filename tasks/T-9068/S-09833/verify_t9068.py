#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9068:
Distinguished-point Pollard 2-kangaroo step overhead 2*sqrt(W) + 2/theta across
theta = 2^(-k) for k in {2, 4, 6, 8} on W = 2^16 = 65536.

Curve: E/F_1050151 : y^2 = x^3 + 3, prime order r = 1052179 > 2^20.
Certified via primality tests on p and r (r != p), Hasse-interval uniqueness
(2*r > p + 1 + 2*sqrt(p)), and strictly unreduced [r]P = O and [r-1]P = -P.

Runs lockstep centered 2-kangaroo (1 tame starting at [W/2]P, 1 wild starting at Q,
32-branch mixed-parity jump table with exact mean s_bar = 0.50*sqrt(W) = 128.0) on
80 identical seeded trials (each trial has its own independent target k_secret in [0, 65535],
independent jump table of exact mean 128.0, and independent hash salt so the 80 post-merge
DP waiting times are genuinely independent rather than correlated onto one tame trail, while
all 4 arms k in {2, 4, 6, 8} share the exact same 80 trials).

Emits flat timing-free scalar ECDLP_RESULT_JSON on stdout; raw wall-clock on stderr.
"""

import json
import math
import random
import sys
import time

SEED = 9068
P = 1050151
B_CURVE = 3
R_ORDER = 1052179
W = 65536
SQRT_W = 256
S_BAR_TARGET = 128.0
N_TARGETS = 80
K_VALUES = (2, 4, 6, 8)
N_JUMPS = 32


def is_prime(n):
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


def inv_mod(a, mod):
    a %= mod
    if a == 0:
        raise ZeroDivisionError("Zero inverse")
    return pow(a, mod - 2, mod)


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return min(r, p - r)
    raise RuntimeError("Expected p == 3 (mod 4)")


def ec_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B_CURVE)) % P == 0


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
        lam = (3 * x1 * x1 * inv_mod(2 * y1, P)) % P
    else:
        lam = ((y2 - y1) * inv_mod(x2 - x1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul(k, pt):
    """Strictly unreduced double-and-add scalar multiplication (NO k %= r)."""
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def find_generator():
    for x in range(1, P):
        rhs = (x * x * x + B_CURVE) % P
        y = sqrt_mod(rhs, P)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("No affine point found")


def make_trial_jumps(rng, point_cache):
    """Build 32 positive mixed-parity jumps in [1, 255] with exact mean 128.0."""
    target_sum = N_JUMPS * int(S_BAR_TARGET)
    jumps = [rng.randint(1, 255) for _ in range(N_JUMPS)]
    cur_sum = sum(jumps)
    while cur_sum != target_sum:
        idx = rng.randrange(N_JUMPS)
        if cur_sum < target_sum and jumps[idx] < 255:
            jumps[idx] += 1
            cur_sum += 1
        elif cur_sum > target_sum and jumps[idx] > 1:
            jumps[idx] -= 1
            cur_sum -= 1
    assert sum(jumps) == target_sum
    jump_pts = [point_cache[s] for s in jumps]
    return jumps, jump_pts


def mix32(x, salt):
    v = (x ^ salt) & 0xFFFFFFFF
    v = ((v ^ (v >> 16)) * 0x45D9F3B) & 0xFFFFFFFF
    v = ((v ^ (v >> 16)) * 0x45D9F3B) & 0xFFFFFFFF
    return v ^ (v >> 16)


def solve_dp_2kangaroo(tame_start_pt, Q, jumps, jump_pts, salt, dp_bits, max_steps=100000):
    """Lockstep centered 2-kangaroo with independent DP bits (low dp_bits of mix32)
    and partition bits (bits 12..16 of mix32).
    Tame starts at [W/2]G; Wild starts at Q.
    Alternates 1 tame step, 1 wild step; counts total EC additions (steps).
    Returns (k_rec, total_steps, dp_table_size).
    """
    mask = (1 << dp_bits) - 1
    dT = W // 2
    pT = tame_start_pt
    dW = 0
    pW = Q

    dp_table = {}
    steps = 0

    if pT is not None and (mix32(pT[0], salt) & mask) == 0:
        dp_table[pT] = (0, dT)
    if pW is not None and (mix32(pW[0], salt) & mask) == 0:
        prev = dp_table.get(pW)
        if prev is not None and prev[0] == 0:
            return (prev[1] - dW) % R_ORDER, steps, len(dp_table)
        dp_table[pW] = (1, dW)

    while steps < max_steps:
        # 1. Tame step
        hT = 0 if pT is None else mix32(pT[0], salt)
        idxT = (hT >> 12) & 31
        pT = ec_add(pT, jump_pts[idxT])
        dT += jumps[idxT]
        steps += 1
        if pT is not None and (mix32(pT[0], salt) & mask) == 0:
            prev = dp_table.get(pT)
            if prev is not None and prev[0] == 1:
                return (dT - prev[1]) % R_ORDER, steps, len(dp_table)
            dp_table[pT] = (0, dT)

        # 2. Wild step
        hW = 0 if pW is None else mix32(pW[0], salt)
        idxW = (hW >> 12) & 31
        pW = ec_add(pW, jump_pts[idxW])
        dW += jumps[idxW]
        steps += 1
        if pW is not None and (mix32(pW[0], salt) & mask) == 0:
            prev = dp_table.get(pW)
            if prev is not None and prev[0] == 0:
                return (prev[1] - dW) % R_ORDER, steps, len(dp_table)
            dp_table[pW] = (1, dW)

    return None, steps, len(dp_table)


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Curve certification
    p_prime = is_prime(P)
    r_prime = is_prime(R_ORDER)
    r_gt_2p20 = R_ORDER > (1 << 20)
    lo = P + 1 - 2 * math.isqrt(P) - 1
    hi = P + 1 + 2 * math.isqrt(P) + 1
    hasse_unique = (lo <= R_ORDER <= hi) and (2 * R_ORDER > hi) and (R_ORDER != P)
    G = find_generator()
    g_on = ec_on_curve(G)
    g_order_ok = (ec_mul(R_ORDER, G) is None) and (ec_mul(R_ORDER - 1, G) == ec_neg(G))
    curve_ok = p_prime and r_prime and r_gt_2p20 and hasse_unique and g_on and g_order_ok
    if not curve_ok:
        violations += 1

    # Precompute [s]G for s in 1..255 and tame_start = [W/2]G
    point_cache = {1: G}
    cur = G
    for s in range(2, 256):
        cur = ec_add(cur, G)
        point_cache[s] = cur
    tame_start_pt = ec_mul(W // 2, G)

    # 2. Generate 80 identical seeded trials (shared across all 4 DP levels k in {2,4,6,8})
    rng = random.Random(SEED)
    trials = []
    for _ in range(N_TARGETS):
        k_sec = rng.randint(0, W - 1)
        Q = ec_mul(k_sec, G)
        jumps, jump_pts = make_trial_jumps(rng, point_cache)
        salt = rng.getrandbits(32)
        trials.append((k_sec, Q, jumps, jump_pts, salt))

    per_k = {}
    all_within_15pct = True
    total_verified = 0

    for k in K_VALUES:
        steps_list = []
        dp_sizes = []
        solved_k = 0
        for k_sec, Q, jumps, jump_pts, salt in trials:
            k_rec, st, dp_sz = solve_dp_2kangaroo(tame_start_pt, Q, jumps, jump_pts, salt, k)
            if k_rec is not None and k_rec == k_sec and ec_mul(k_rec, G) == Q:
                solved_k += 1
                total_verified += 1
            else:
                violations += 1
            steps_list.append(st)
            dp_sizes.append(dp_sz)

        mean_steps = sum(steps_list) / float(N_TARGETS)
        mean_dp = sum(dp_sizes) / float(N_TARGETS)
        theo_steps = 2.0 * SQRT_W + float(1 << (k + 1))
        ratio = mean_steps / theo_steps
        in_15 = (0.85 <= ratio <= 1.15)
        if not in_15:
            all_within_15pct = False

        per_k[k] = {
            "solved": solved_k,
            "mean_steps": round(mean_steps, 4),
            "theo_steps": round(theo_steps, 4),
            "ratio": round(ratio, 6),
            "in_15pct": in_15,
            "mean_dp_size": round(mean_dp, 4),
            "min_steps": min(steps_list),
            "max_steps": max(steps_list),
        }
        sys.stderr.write(
            f"[k={k}] theta=1/{1<<k} mean_steps={mean_steps:.2f} theo={theo_steps:.1f} "
            f"ratio={ratio:.4f} mean_dp={mean_dp:.2f} solved={solved_k}/{N_TARGETS}\n"
        )

    m2 = per_k[2]["mean_steps"]
    m4 = per_k[4]["mean_steps"]
    m6 = per_k[6]["mean_steps"]
    m8 = per_k[8]["mean_steps"]

    k8_vs_k2_pct = (m8 - m2) / m2 * 100.0
    k4_vs_k2_pct = (m4 - m2) / m2 * 100.0
    k4_vs_2sqrtW_pct = (m4 - 2.0 * SQRT_W) / (2.0 * SQRT_W) * 100.0

    k8_inflates_gt_70pct = k8_vs_k2_pct > 70.0
    k4_adds_lt_12pct_vs_k2 = k4_vs_k2_pct < 12.0
    k4_adds_lt_12pct_vs_base = k4_vs_2sqrtW_pct < 12.0
    all_100pct_verified = (total_verified == len(K_VALUES) * N_TARGETS)

    hypothesis_ok = (
        violations == 0
        and curve_ok
        and all_100pct_verified
        and all_within_15pct
        and k8_inflates_gt_70pct
        and k4_adds_lt_12pct_vs_k2
    )

    res = {
        "task": "T-9068",
        "seed": SEED,
        "p": P,
        "b": B_CURVE,
        "r": R_ORDER,
        "g_x": G[0],
        "g_y": G[1],
        "curve_certified": curve_ok,
        "W": W,
        "sqrt_W": SQRT_W,
        "s_bar": S_BAR_TARGET,
        "n_jumps": N_JUMPS,
        "n_targets": N_TARGETS,
        "total_verified": total_verified,
        "k2_mean_steps": per_k[2]["mean_steps"],
        "k2_theo_steps": per_k[2]["theo_steps"],
        "k2_ratio": per_k[2]["ratio"],
        "k2_in_15pct": per_k[2]["in_15pct"],
        "k2_mean_dp_size": per_k[2]["mean_dp_size"],
        "k4_mean_steps": per_k[4]["mean_steps"],
        "k4_theo_steps": per_k[4]["theo_steps"],
        "k4_ratio": per_k[4]["ratio"],
        "k4_in_15pct": per_k[4]["in_15pct"],
        "k4_mean_dp_size": per_k[4]["mean_dp_size"],
        "k6_mean_steps": per_k[6]["mean_steps"],
        "k6_theo_steps": per_k[6]["theo_steps"],
        "k6_ratio": per_k[6]["ratio"],
        "k6_in_15pct": per_k[6]["in_15pct"],
        "k6_mean_dp_size": per_k[6]["mean_dp_size"],
        "k8_mean_steps": per_k[8]["mean_steps"],
        "k8_theo_steps": per_k[8]["theo_steps"],
        "k8_ratio": per_k[8]["ratio"],
        "k8_in_15pct": per_k[8]["in_15pct"],
        "k8_mean_dp_size": per_k[8]["mean_dp_size"],
        "all_within_15pct": all_within_15pct,
        "k8_vs_k2_inflation_pct": round(k8_vs_k2_pct, 4),
        "k4_vs_k2_overhead_pct": round(k4_vs_k2_pct, 4),
        "k4_vs_2sqrtW_overhead_pct": round(k4_vs_2sqrtW_pct, 4),
        "k8_inflates_gt_70pct": k8_inflates_gt_70pct,
        "k4_adds_lt_12pct_vs_k2": k4_adds_lt_12pct_vs_k2,
        "k4_adds_lt_12pct_vs_base": k4_adds_lt_12pct_vs_base,
        "hypothesis_verdict": "verified" if hypothesis_ok else "falsified",
        "violations": violations,
    }

    assert violations == 0, f"Found {violations} violations"
    elapsed = time.perf_counter() - t0
    sys.stderr.write(
        f"[timing] verify_t9068.py elapsed={elapsed:.3f}s "
        f"k8_vs_k2=+{k8_vs_k2_pct:.2f}% k4_vs_k2=+{k4_vs_k2_pct:.2f}% "
        f"verdict={res['hypothesis_verdict']}\n"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()

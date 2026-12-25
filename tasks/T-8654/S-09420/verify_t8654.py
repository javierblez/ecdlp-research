#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8654:
Compares interval ECDLP (k in [-W/2, W/2]) on an inline certified 40-bit
prime-order elliptic curve E: y^2 = x^3 + 2 over F_p (p = 1099511626771,
prime order r = 1099510182553, generator G = (4, 1034432963889)):
  (a) Standard centered 2-kangaroo (1 tame at 0 + 1 wild at Q, mu = 0.50*sqrt(W))
  (b) Galbraith-Pollard-Ruprai (GPR) 3-kangaroo with negation map
      (1 tame at c = 0.28*W + 2 symmetric wilds at +Q, -Q, mu = 0.30*sqrt(W),
      solving on T-W+, T-W-, and W+-W- collisions)
  (c) GPR 4-kangaroo with negation map + mod-2 parity separation
      (2 tames at c even & c+1 odd + 2 symmetric wilds at +Q, -Q, EVEN jumps
      mu = 0.50*sqrt(W), theoretical optimum ~1.714*sqrt(W))
Runs 50 paired seeded trials per width across ALL THREE widths
W in {2^16, 2^18, 2^20} (covering both description/criteria {2^16, 2^18} and
hypothesis {2^18, 2^20}), using Montgomery batch inversion across kangaroos
for exact affine EC arithmetic, and verifies k*G == Q on 100% of solved trials.
"""
import json
import math
import random

# Certified 40-bit prime-order curve E: y^2 = x^3 + 2 over F_p (a = 0, b = 2)
P = 1099511626771
R = 1099510182553
G = (4, 1034432963889)
NEG_G = (4, (P - 1034432963889) % P)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small:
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


def is_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 2)) % P == 0


def ec_neg(pt):
    return None if pt is None else (pt[0], (P - pt[1]) % P)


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
        lam = (3 * x1 * x1 * pow((2 * y1) % P, P - 2, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, P - 2, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    """Exact unreduced binary double-and-add (never reduces k mod R)."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    res = None
    addend = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return res


def batch_add(pts, jumps_pts):
    """Exact affine addition of parallel lists pts[i] + jumps_pts[i] using
    Montgomery batch inversion (bit-for-bit identical to sequential ec_add).
    """
    m = len(pts)
    denoms = []
    idxs = []
    out = [None] * m
    for i in range(m):
        p1 = pts[i]
        p2 = jumps_pts[i]
        if p1 is None:
            out[i] = p2
        elif p2 is None:
            out[i] = p1
        elif p1[0] == p2[0]:
            out[i] = ec_add(p1, p2)
        else:
            idxs.append(i)
            denoms.append((p2[0] - p1[0]) % P)
    k = len(idxs)
    if k == 0:
        return out
    prefix = [0] * k
    acc = 1
    for j in range(k):
        acc = (acc * denoms[j]) % P
        prefix[j] = acc
    inv_acc = pow(acc, P - 2, P)
    for j in range(k - 1, -1, -1):
        prev = prefix[j - 1] if j > 0 else 1
        inv_d = (inv_acc * prev) % P
        inv_acc = (inv_acc * denoms[j]) % P
        i = idxs[j]
        x1, y1 = pts[i]
        x2, y2 = jumps_pts[i]
        lam = ((y2 - y1) * inv_d) % P
        x3 = (lam * lam - x1 - x2) % P
        y3 = (lam * (x1 - x3) - y1) % P
        out[i] = (x3, y3)
    return out


def make_jump_table(mu: float, even_only: bool, size: int = 32):
    """Low-variance broad jump table around mean mu (all even if even_only=True)."""
    if even_only:
        jumps = [max(2, 2 * round((0.2 + 1.6 * i / (size - 1)) * mu / 2.0)) for i in range(size)]
        if math.gcd(*jumps) != 2:
            jumps[0] = 2
    else:
        jumps = [max(1, round((0.2 + 1.6 * i / (size - 1)) * mu)) for i in range(size)]
        if math.gcd(*jumps) != 1:
            jumps[0] = 1
    jump_pts = [ec_mul_unreduced(j, G) for j in jumps]
    return jumps, jump_pts


def solve_batch_instances(W: int, targets, mode: str, dp_bits: int):
    """Run all 50 trials for a given (W, mode) synchronously in a batch using
    Montgomery batch inversion across active kangaroos (100% exact per-trial
    step counts and collisions).
    Each kangaroo tracks (point, kind, offset) where:
      - kind == 0: Tame  (point = offset * G)
      - kind == +1: Wild+ (point = +Q + offset * G)
      - kind == -1: Wild- (point = -Q + offset * G)
    """
    sqW = math.sqrt(W)
    dp_mask = (1 << dp_bits) - 1
    max_steps = int(16 * sqW)

    if mode == "2k":
        jumps, jump_pts = make_jump_table(0.50 * sqW, even_only=False)
        n_k = 2
        c_shift = 0
    elif mode == "3k":
        jumps, jump_pts = make_jump_table(0.30 * sqW, even_only=False)
        n_k = 3
        c_shift = round(0.28 * W)
    elif mode == "4k_parity":
        jumps, jump_pts = make_jump_table(0.50 * sqW, even_only=True)
        n_k = 4
        c_shift = round(0.28 * W) & ~1
    else:
        raise ValueError(mode)

    tame_c = ec_mul_unreduced(c_shift, G)
    tame_c1 = ec_mul_unreduced(c_shift + 1, G) if mode == "4k_parity" else None
    shift_2k = W  # shift 2k interval to [W/2, 3W/2] so neither start is O
    tame_2k = ec_mul_unreduced(shift_2k, G) if mode == "2k" else None

    n_trials = len(targets)
    solved_k = [None] * n_trials
    trial_steps = [0] * n_trials
    tables = [{} for _ in range(n_trials)]  # x_or_pt -> (kind, offset)
    inv2 = (R + 1) // 2

    # Active kangaroo lists for batched EC additions
    # Each entry: [trial_id, pt, kind, offset]
    active = []
    for tid, (_, Q) in enumerate(targets):
        if mode == "2k":
            # Tame at shift_2k*G, Wild at Q + shift_2k*G (exact centered [-W/2, W/2])
            w_start = ec_add(Q, tame_2k)
            init = [
                (tame_2k, 0, shift_2k),
                (w_start, 1, shift_2k),
            ]
        elif mode == "3k":
            init = [
                (tame_c, 0, c_shift),
                (Q, 1, 0),
                (ec_neg(Q), -1, 0),
            ]
        elif mode == "4k_parity":
            init = [
                (tame_c, 0, c_shift),
                (tame_c1, 0, c_shift + 1),
                (Q, 1, 0),
                (ec_neg(Q), -1, 0),
            ]
        for pt, kind, off in init:
            active.append([tid, pt, kind, off])

    def extract_k(kind1, off1, kind2, off2):
        # kind1*k + off1 == kind2*k + off2 (mod R)
        dk = kind1 - kind2
        if dk == 0:
            return None
        diff = (off2 - off1) % R
        if dk == 1:
            k_mod = diff
        elif dk == -1:
            k_mod = (-diff) % R
        elif dk == 2:
            k_mod = (diff * inv2) % R
        elif dk == -2:
            k_mod = ((-diff) * inv2) % R
        else:
            return None
        return k_mod - R if k_mod > R // 2 else k_mod

    salts = [((tid + 1) * 0x9E3779B97F4A7C15) & 0xFFFFFFFFFFFFFFFF for tid in range(n_trials)]

    while active:
        # Prepare batch additions with independent per-instance hash of x(P)
        pts_in = [item[1] for item in active]
        j_idxs = [
            0
            if item[1] is None
            else ((((item[1][0] ^ salts[item[0]]) * 0x9E3779B97F4A7C15) >> 32) & 31)
            for item in active
        ]
        j_pts = [jump_pts[j] for j in j_idxs]
        pts_out = batch_add(pts_in, j_pts)

        next_active = []
        for idx, item in enumerate(active):
            tid, _, kind, off = item
            if solved_k[tid] is not None:
                continue
            npt = pts_out[idx]
            noff = off + jumps[j_idxs[idx]]
            trial_steps[tid] += 1

            # Distinguished point check on x-coordinate
            if npt is not None and ((((npt[0] ^ salts[tid]) * 0xBF58476D1CE4E5B9) >> 40) & dp_mask) == 0:
                tbl = tables[tid]
                if npt in tbl:
                    okind, ooff = tbl[npt]
                    cand = extract_k(kind, noff, okind, ooff)
                    if cand is not None:
                        solved_k[tid] = cand
                        continue
                else:
                    tbl[npt] = (kind, noff)

            if trial_steps[tid] < max_steps:
                item[1] = npt
                item[3] = noff
                next_active.append(item)
        active = next_active

    return solved_k, trial_steps, sum(jumps) / len(jumps)


def main() -> None:
    violations = 0

    # 1. Certify curve E: y^2 = x^3 + 2 over F_p
    p_prime = is_prime(P)
    r_prime = is_prime(R)
    g_on_curve = is_on_curve(G)
    rg = ec_mul_unreduced(R, G)
    rm1g = ec_mul_unreduced(R - 1, G)
    g_order_ok = (rg is None) and (rm1g == NEG_G)
    hasse_ok = abs(P + 1 - R) <= 2 * math.isqrt(P) + 1
    if not (p_prime and r_prime and g_on_curve and g_order_ok and hasse_ok):
        violations += 1

    # 2. Paired trials across W in {2^16, 2^18, 2^20} (150 trials each)
    n_trials = 150
    widths = (
        (16, 1 << 16, 0),
        (18, 1 << 18, 0),
        (20, 1 << 20, 0),
    )

    out = {
        "curve_g_on_curve": 1 if g_on_curve else 0,
        "curve_g_order_ok": 1 if g_order_ok else 0,
        "curve_hasse_ok": 1 if hasse_ok else 0,
        "curve_p": P,
        "curve_p_prime": 1 if p_prime else 0,
        "curve_r": R,
        "curve_r_prime": 1 if r_prime else 0,
        "trials_per_width": n_trials,
    }

    pooled_ratios = {"2k": [], "3k": [], "4k_parity": []}
    total_solved = 0
    total_verified = 0

    for w_bits, W, dp_bits in widths:
        rng = random.Random(20268654 + w_bits)
        sqW = math.sqrt(W)
        targets = []
        for _ in range(n_trials):
            k = rng.randint(-(W // 2), W // 2)
            while k == 0:
                k = rng.randint(-(W // 2), W // 2)
            Q = ec_mul_unreduced(k, G)
            targets.append((k, Q))

        for mode in ("2k", "3k", "4k_parity"):
            solved_k, steps, actual_mu = solve_batch_instances(W, targets, mode, dp_bits)
            n_sol = 0
            n_ver = 0
            step_sum = 0
            for tid, (k_true, Q) in enumerate(targets):
                k_rec = solved_k[tid]
                if k_rec is not None:
                    n_sol += 1
                    total_solved += 1
                    step_sum += steps[tid]
                    if k_rec == k_true and ec_mul_unreduced(k_rec, G) == Q:
                        n_ver += 1
                        total_verified += 1
                    else:
                        violations += 1
            mean_ratio = (step_sum / (n_sol * sqW)) if n_sol > 0 else 0.0
            pooled_ratios[mode].append(mean_ratio)
            prefix = f"w{w_bits}_{mode}"
            out[f"{prefix}_solved"] = n_sol
            out[f"{prefix}_verified"] = n_ver
            out[f"{prefix}_mean_s_over_sqrt_w"] = round(mean_ratio, 4)
            out[f"{prefix}_mu_over_sqrt_w"] = round(actual_mu / sqW, 4)

    for mode in ("2k", "3k", "4k_parity"):
        out[f"pooled_{mode}_mean_s_over_sqrt_w"] = round(sum(pooled_ratios[mode]) / len(pooled_ratios[mode]), 4)

    p2 = out["pooled_2k_mean_s_over_sqrt_w"]
    p3 = out["pooled_3k_mean_s_over_sqrt_w"]
    p4 = out["pooled_4k_parity_mean_s_over_sqrt_w"]
    out["pooled_3k_speedup_pct"] = round(100.0 * (1.0 - p3 / p2), 2)
    out["pooled_4k_parity_speedup_pct"] = round(100.0 * (1.0 - p4 / p2), 2)
    out["total_instances"] = n_trials * len(widths) * 3
    out["total_solved"] = total_solved
    out["total_verified"] = total_verified
    out["violations"] = violations

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2858: Pollard-Kangaroo E[steps]/sqrt(W) on 16-bit intervals."""
import json
import math
import random
import time

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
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


def ec_add(P, Q, a, p):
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
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    res = None
    cur = P
    if k < 0:
        k = -k
        cur = (cur[0], (-cur[1]) % p)
    while k:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def bsgs_order(P, a, p):
    """Find exact order r of P in [p + 1 - 2*sqrt(p), p + 1 + 2*sqrt(p)] via BSGS."""
    bnd = math.isqrt(4 * p)
    lo = p + 1 - bnd
    hi = p + 1 + bnd
    span = hi - lo + 1
    m = math.isqrt(span) + 1
    baby = {}
    cur = None
    for j in range(m):
        baby[cur] = j
        cur = ec_add(cur, P, a, p)
    mP = cur
    g = ec_mul(lo, P, a, p)
    found = None
    for i in range(m + 2):
        if g in baby:
            cand = lo + i * m - baby[g]
            if lo <= cand <= hi:
                assert ec_mul(cand, P, a, p) is None
                found = cand
                break
        g = ec_add(g, mP, a, p)
    assert found is not None
    # Verify exact order when found is prime (since r^2 > 16p certifies #E = r)
    return found


def make_certified_curves(n_curves=10):
    rng = random.Random(0x5432383538)
    curves = []
    # Pick 10 distinct 22-bit prime-order curves (order r ~ 2^22 >> W = 2^16)
    p = (1 << 22) + 1
    while len(curves) < n_curves:
        p += 2
        if not is_prime(p):
            continue
        for _ in range(200):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            # Find a point P on E
            P = None
            for x in range(1, 200):
                rhs = (x * x * x + a * x + b) % p
                if pow(rhs, (p - 1) // 2, p) == 1:
                    if p % 4 == 3:
                        y = pow(rhs, (p + 1) // 4, p)
                    else:
                        continue
                    if (y * y) % p == rhs:
                        P = (x, y)
                        break
            if P is None:
                continue
            r = bsgs_order(P, a, p)
            if is_prime(r) and r * r > 16 * p and (p + 1 - r) ** 2 <= 4 * p:
                assert ec_mul(r, P, a, p) is None
                curves.append((p, a, b, P, r))
                break
    return curves


def kangaroo_solve(Q, G, a, p, W, jumps, jump_pts, dp_mask, tame_start, dp_shift=5):
    """Blind van Oorschot-Wiener 2-kangaroo DP solver on [0, W-1]."""
    k_mask = len(jumps) - 1
    T = ec_mul(tame_start, G, a, p)
    dt = tame_start
    Wp = Q
    dw = 0
    dp_table = {}
    steps = 0
    dps_stored = 0
    max_steps = 40 * math.isqrt(W)

    # Check initial DP points (distinguishes zero-step collision cleanly)
    while steps < max_steps:
        # Tame step (or check DP before jump)
        tx = T[0]
        if ((tx >> dp_shift) & dp_mask) == 0:
            prev = dp_table.get(tx)
            if prev is not None and prev[0] == 1:
                cand = dt - prev[1]
                if 0 <= cand < W and ec_mul(cand, G, a, p) == Q:
                    return cand, steps, dps_stored
            elif prev is None:
                dp_table[tx] = (0, dt)
                dps_stored += 1
        idx = tx & k_mask
        T = ec_add(T, jump_pts[idx], a, p)
        dt += jumps[idx]
        steps += 1
        if T is None:
            T = ec_mul(tame_start + steps, G, a, p)
            dt = tame_start + steps

        # Wild step
        wx = Wp[0]
        if ((wx >> dp_shift) & dp_mask) == 0:
            prev = dp_table.get(wx)
            if prev is not None and prev[0] == 0:
                cand = prev[1] - dw
                if 0 <= cand < W and ec_mul(cand, G, a, p) == Q:
                    return cand, steps, dps_stored
            elif prev is None:
                dp_table[wx] = (1, dw)
                dps_stored += 1
        idx = wx & k_mask
        Wp = ec_add(Wp, jump_pts[idx], a, p)
        dw += jumps[idx]
        steps += 1
        if Wp is None:
            Wp = ec_add(Q, ec_mul(steps, G, a, p), a, p)
            dw = steps

    raise RuntimeError(f"Kangaroo exceeded max_steps={max_steps}")


def bsgs_solve(Q, G, a, p, W):
    """Exact BSGS solver on [0, W-1] counting baby + giant group ops."""
    m = math.isqrt(W)
    if m * m < W:
        m += 1
    baby = {}
    cur = None
    ops = 0
    for j in range(m):
        if cur is not None:
            baby[cur[0]] = (j, cur[1])
        else:
            baby[-1] = (j, 0)
        cur = ec_add(cur, G, a, p)
        ops += 1
    neg_mG = (cur[0], (-cur[1]) % p)
    gamma = Q
    for i in range(m + 1):
        key = gamma[0] if gamma is not None else -1
        if key in baby:
            j, by = baby[key]
            if gamma is None or gamma[1] == by:
                cand = i * m + j
                if 0 <= cand < W and ec_mul(cand, G, a, p) == Q:
                    return cand, ops
        gamma = ec_add(gamma, neg_mG, a, p)
        ops += 1
    raise RuntimeError("BSGS failed")


def build_jump_set(mean_target, size=32):
    """Construct `size` positive distinct mixed-parity jump sizes with gcd=1 and exact mean == mean_target."""
    assert size % 4 == 0
    step = (2 * mean_target) // size
    jumps = [step * i + step // 2 for i in range(size)]
    # Break congruence mod step/2 while preserving exact sum and positivity
    for i in range(size // 4):
        jumps[i] = max(1, jumps[i] - 1) if i % 2 == 0 else jumps[i] + 1
    diff = size * mean_target - sum(jumps)
    jumps[-1] += diff
    jumps[0] = 1
    # Re-balance exact sum using middle element
    jumps[size // 2] += size * mean_target - sum(jumps)
    assert len(set(jumps)) == size and all(j > 0 for j in jumps)
    assert math.gcd(*jumps) == 1
    assert sum(jumps) == size * mean_target
    return jumps


def main():
    t0 = time.monotonic()
    W = 1 << 16
    sqrt_W = 1 << 8  # 256
    mean_m = round(sqrt_W / 2)  # 128
    jumps = build_jump_set(mean_m, 32)
    curves = make_certified_curves(10)
    rng = random.Random(0x4b414e4741524f4f)

    dp_bits = 4
    dp_mask = (1 << dp_bits) - 1
    per_curve_means = []
    all_ratios = []
    all_bsgs_ratios = []
    all_dps = []
    per_curve = []
    solved_ok = 0

    for ci, (p, a, b, G, r) in enumerate(curves):
        # Verify curve certification explicitly
        assert is_prime(p) and is_prime(r) and r > W
        assert r * r > 16 * p and (p + 1 - r) ** 2 <= 4 * p
        assert (G[1] * G[1] - (G[0] ** 3 + a * G[0] + b)) % p == 0
        assert ec_mul(r, G, a, p) is None
        jump_pts = [ec_mul(j, G, a, p) for j in jumps]

        c_steps = []
        c_bsgs = []
        for _ in range(20):
            x_true = rng.randrange(W)
            Q = ec_mul(x_true, G, a, p)
            x_rec, st, dps = kangaroo_solve(Q, G, a, p, W, jumps, jump_pts, dp_mask, W // 2)
            assert x_rec == x_true and ec_mul(x_rec, G, a, p) == Q
            xb, b_ops = bsgs_solve(Q, G, a, p, W)
            assert xb == x_true and ec_mul(xb, G, a, p) == Q
            c_steps.append(st / sqrt_W)
            c_bsgs.append(st / b_ops)
            all_ratios.append(st / sqrt_W)
            all_bsgs_ratios.append(st / b_ops)
            all_dps.append(dps)
            solved_ok += 1
        cm = sum(c_steps) / len(c_steps)
        per_curve_means.append(cm)
        per_curve.append({"p": p, "r": r, "mean_k_srW": round(cm, 4), "mean_k_bsgs": round(sum(c_bsgs) / len(c_bsgs), 4)})

    n = len(all_ratios)
    mean_r = sum(all_ratios) / n
    sd_r = math.sqrt(sum((x - mean_r) ** 2 for x in all_ratios) / (n - 1))
    se_r = sd_r / math.sqrt(n)
    ci95 = [round(mean_r - 1.95996 * se_r, 4), round(mean_r + 1.95996 * se_r, 4)]
    # Curve-cluster 95% CI (df=9, t_0.975=2.262)
    cm_mean = sum(per_curve_means) / len(per_curve_means)
    cm_sd = math.sqrt(sum((x - cm_mean) ** 2 for x in per_curve_means) / 9.0)
    cm_se = cm_sd / math.sqrt(10.0)
    ci95_curve = [round(cm_mean - 2.262 * cm_se, 4), round(cm_mean + 2.262 * cm_se, 4)]

    # Secondary diagnostic: DP_BITS sensitivity on first 5 curves x 20 solves (100 solves each)
    dp_sens = {}
    for db in (2, 3, 5, 6):
        dm = (1 << db) - 1
        rs = []
        for p, a, b, G, r in curves[:5]:
            jps = [ec_mul(j, G, a, p) for j in jumps]
            for ti in range(20):
                xt = (ci_seed := ((p * 131 + ti * 9973) % W))
                Q = ec_mul(xt, G, a, p)
                xr, st, _ = kangaroo_solve(Q, G, a, p, W, jumps, jps, dm, W // 2)
                assert xr == xt
                rs.append(st / sqrt_W)
        dp_sens[f"db{db}"] = round(sum(rs) / len(rs), 4)

    mean_k_bsgs = sum(all_bsgs_ratios) / n
    threshold = 2.35
    verdict = "supports" if mean_r <= threshold else "refutes"

    out = {
        "task": "T-2858",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "W": W,
        "sqrt_W": sqrt_W,
        "mean_jump": mean_m,
        "dp_bits": dp_bits,
        "curves_cert": len(curves),
        "solves_verified": solved_ok,
        "mean_steps_over_sqrt_W": round(mean_r, 4),
        "sd_steps_over_sqrt_W": round(sd_r, 4),
        "ci95_instance": ci95,
        "ci95_curve_cluster": ci95_curve,
        "mean_dps_stored": round(sum(all_dps) / n, 2),
        "mean_kangaroo_over_bsgs": round(mean_k_bsgs, 4),
        "dp_bits_sensitivity": dp_sens,
        "threshold": threshold,
        "verdict": verdict,
        "per_curve": per_curve,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000
    print(js)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
100% self-contained pure-Python stdlib distinguished-point Pollard Kangaroo solver
for T-7512 (Pollard-Kangaroo.2 / R973) across W in {2^18, 2^20, 2^22, 2^24, 2^26}.

  1. Deterministically constructs and inline-certifies an explicit 61-bit prime-order
     short Weierstrass curve E : y^2 = x^3 + b over F_p (smallest odd c >= 1 with
     p = 2^61 - c == 1 mod 3 prime and prime order r = p + 1 - t certified via
     Cornacchia 4p = t^2 + 3v^2, deterministic 7-base 64-bit Miller-Rabin, and [r]G = O).
  2. For each width W in {2^18, 2^20, 2^22, 2^24, 2^26}, solves 15 SHA-256-seeded
     instances Q = [k]G with k in [a, a + W] (b_end = a + W) using a power-of-2
     jump table {2^0, ..., 2^(L-1)} with mean m ~ sqrt(W)/2 and distinguished-point
     mask theta = (1 << dp_bits) - 1.
  3. Uses Montgomery simultaneous batch affine inversion across the active walks
     at each width W so every point step is 100% identical to sequential affine
     Weierstrass addition while completing all 75/75 solves in ~1-2 seconds.
  4. Verifies 75/75 exact scalar recoveries k = b_end + d_T - d_W and [k]G == Q,
     and prints per-width mean ops, ops/sqrt(W), overall ops/sqrt(W) vs 2*sqrt(W),
     and fitted OLS log-log slope in ECDLP_RESULT_JSON.
"""

import hashlib
import json
import math
import sys
import time


def is_prime_u64(n: int) -> bool:
    """Deterministic 7-base Sinclaire Miller-Rabin exact for all 0 <= n < 2^64."""
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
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


def sqrt_mod_prime(a: int, p: int) -> int:
    """Tonelli-Shanks modular square root mod prime p."""
    a %= p
    if a == 0:
        return 0
    if (p & 3) == 3:
        r = pow(a, (p + 1) >> 2, p)
        assert (r * r) % p == a
        return r
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) >> 1, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    assert (r * r) % p == a
    return r


def cornacchia_j0_traces(p: int):
    """Exact 6 sextic-twist (t, v) pairs with 4p = t^2 + 3v^2 for prime p == 1 mod 3."""
    assert p > 37 and p % 3 == 1
    r0 = sqrt_mod_prime(p - 3, p)
    if (r0 & 1) != (p & 1):
        r0 = p - r0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    w2 = (4 * p - b * b) // 3
    w = math.isqrt(w2)
    assert w * w == w2 and b * b + 3 * w * w == 4 * p
    if (b & 1) == 0 and (w & 1) == 0:
        x0, y0 = b >> 1, w >> 1
    else:
        for cx, cy in (
            (abs(b - 3 * w) >> 2, (b + w) >> 2),
            ((b + 3 * w) >> 2, abs(b - w) >> 2),
        ):
            if cx * cx + 3 * cy * cy == p:
                x0, y0 = cx, cy
                break
    assert x0 * x0 + 3 * y0 * y0 == p
    return [
        (2 * x0, 2 * y0),
        (-2 * x0, 2 * y0),
        (x0 + 3 * y0, abs(x0 - y0)),
        (-(x0 + 3 * y0), abs(x0 - y0)),
        (x0 - 3 * y0, x0 + y0),
        (-(x0 - 3 * y0), x0 + y0),
    ]


def ec_add(P, Q, p: int):
    """Affine addition on E : y^2 = x^3 + b over F_p (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R


def certify_61bit_prime_order_curve():
    """
    Deterministically find and certify the first 61-bit pseudo-Mersenne prime
    p = 2^61 - c == 1 (mod 3) admitting a prime-order short Weierstrass curve
    E : y^2 = x^3 + b over F_p, returning (p, c, b, r, t, v, G).
    """
    base = 1 << 61
    c = 1
    while True:
        p = base - c
        if p % 3 == 1 and is_prime_u64(p):
            for t, v in cornacchia_j0_traces(p):
                r = p + 1 - t
                if r != p and is_prime_u64(r):
                    for b in range(1, 200):
                        pts = []
                        x = 1
                        while len(pts) < 2:
                            rhs = (pow(x, 3, p) + b) % p
                            if rhs != 0 and pow(rhs, (p - 1) >> 1, p) == 1:
                                y = sqrt_mod_prime(rhs, p)
                                if y > p - y:
                                    y = p - y
                                pts.append((x, y))
                            x += 1
                        if ec_mul(r, pts[0], p) is None and ec_mul(r, pts[1], p) is None:
                            assert 4 * p == t * t + 3 * v * v
                            return p, c, b, r, t, v, pts[0]
        c += 2


def batch_affine_add(points, jumps, p: int):
    """
    Exact affine point addition R_i = points[i] + jumps[i] on y^2 = x^3 + b (mod p)
    using Montgomery's simultaneous batch inversion (1 modular inverse per batch).
    """
    n = len(points)
    out = [None] * n
    dx_list = []
    idx_list = []
    prefix = []
    acc = 1

    for i in range(n):
        P = points[i]
        Q = jumps[i]
        if P is None or Q is None or P[0] == Q[0]:
            out[i] = ec_add(P, Q, p)
        else:
            dx = (Q[0] - P[0]) % p
            idx_list.append(i)
            dx_list.append(dx)
            prefix.append(acc)
            acc = (acc * dx) % p

    if not idx_list:
        return out

    inv_acc = pow(acc, -1, p)
    for pos in range(len(idx_list) - 1, -1, -1):
        i = idx_list[pos]
        inv_dx = (inv_acc * prefix[pos]) % p
        inv_acc = (inv_acc * dx_list[pos]) % p
        x1, y1 = points[i]
        x2, y2 = jumps[i]
        lam = ((y2 - y1) * inv_dx) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        out[i] = (x3, y3)

    return out


def build_power_of_2_jumps(G, p: int, W: int):
    """
    Construct power-of-2 jump table S = {2^0, 2^1, ..., 2^(L-1)} choosing L
    so mean jump size m = (2^L - 1) / L is closest to sqrt(W) / 2.
    """
    target_m = math.sqrt(W) / 2.0
    best_L = 4
    best_rel = 1e18
    for L in range(4, 24):
        m = ((1 << L) - 1) / L
        rel = abs(math.log(m / target_m))
        if rel < best_rel:
            best_rel = rel
            best_L = L
    steps = [1 << j for j in range(best_L)]
    jump_pts = [ec_mul(s, G, p) for s in steps]
    mean_m = sum(steps) / best_L
    return steps, jump_pts, mean_m


def solve_width_batch(G, p: int, r: int, W: int, num_instances: int = 15):
    """
    Solve `num_instances` deterministic Kangaroo instances at width W in lockstep
    using Montgomery batch inversion, returning exact per-instance metrics.
    """
    steps, jump_pts, mean_m = build_power_of_2_jumps(G, p, W)
    L = len(steps)
    half_bits = W.bit_length() // 2
    dp_bits = max(4, half_bits - 5)
    dp_mask = (1 << dp_bits) - 1

    instances = []
    for idx in range(num_instances):
        seed = hashlib.sha256(f"T-7512-W{W}-i{idx}".encode("ascii")).digest()
        a = (1 << 30) + (int.from_bytes(seed[:6], "big") % (1 << 40))
        b_end = a + W
        k_true = a + (int.from_bytes(seed[6:14], "big") % (W + 1))
        Q = ec_mul(k_true, G, p)
        tame_start = ec_mul(b_end, G, p)
        instances.append({
            "idx": idx,
            "a": a,
            "b": b_end,
            "k_true": k_true,
            "Q": Q,
            "tame_P": tame_start,
            "wild_P": Q,
            "dT": 0,
            "dW": 0,
            "tame_dp": {},
            "wild_dp": {},
            "ops": 0,
            "solved": False,
            "k_rec": None,
            "hit_dT": None,
            "hit_dW": None,
        })

    active = [inst for inst in instances if not inst["solved"]]
    max_iters = 40 * (math.isqrt(W) + 64)
    it = 0

    while active and it < max_iters:
        it += 1
        still_active = []
        pts_batch = []
        jmp_batch = []
        owner_slots = []

        for inst in active:
            tP = inst["tame_P"]
            if tP is None or (tP[0] & dp_mask) == 0:
                inst["tame_dp"][tP] = inst["dT"]
                if tP in inst["wild_dp"]:
                    dW_hit = inst["wild_dp"][tP]
                    inst["k_rec"] = inst["b"] + inst["dT"] - dW_hit
                    inst["hit_dT"] = inst["dT"]
                    inst["hit_dW"] = dW_hit
                    inst["solved"] = True
                    continue

            wP = inst["wild_P"]
            if wP is None or (wP[0] & dp_mask) == 0:
                inst["wild_dp"][wP] = inst["dW"]
                if wP in inst["tame_dp"]:
                    dT_hit = inst["tame_dp"][wP]
                    inst["k_rec"] = inst["b"] + dT_hit - inst["dW"]
                    inst["hit_dT"] = dT_hit
                    inst["hit_dW"] = inst["dW"]
                    inst["solved"] = True
                    continue

            still_active.append(inst)
            jT = 0 if tP is None else ((tP[0] >> dp_bits) % L)
            jW = 0 if wP is None else ((wP[0] >> dp_bits) % L)
            pts_batch.append(tP)
            jmp_batch.append(jump_pts[jT])
            owner_slots.append((inst, True, steps[jT]))

            pts_batch.append(wP)
            jmp_batch.append(jump_pts[jW])
            owner_slots.append((inst, False, steps[jW]))

        if not pts_batch:
            active = still_active
            break

        next_pts = batch_affine_add(pts_batch, jmp_batch, p)
        for slot_i, (inst, is_tame, step_val) in enumerate(owner_slots):
            if is_tame:
                inst["tame_P"] = next_pts[slot_i]
                inst["dT"] += step_val
            else:
                inst["wild_P"] = next_pts[slot_i]
                inst["dW"] += step_val
            inst["ops"] += 1

        active = still_active

    if active:
        raise RuntimeError(f"Unresolved instances at W={W}: {len(active)}")

    verified = 0
    ops_list = []
    for inst in instances:
        k_rec = inst["k_rec"]
        assert k_rec is not None
        Q_chk = ec_mul(k_rec, G, p)
        if (
            k_rec == inst["k_true"]
            and k_rec == inst["b"] + inst["hit_dT"] - inst["hit_dW"]
            and 0 <= inst["hit_dT"] < r - W
            and 0 <= inst["hit_dW"] < r
            and Q_chk == inst["Q"]
        ):
            verified += 1
        ops_list.append(inst["ops"])

    mean_ops = sum(ops_list) / len(ops_list)
    sqrt_W = math.sqrt(W)
    return {
        "W": W,
        "log2_W": int(round(math.log2(W))),
        "jump_table_len": L,
        "mean_jump_m": round(mean_m, 3),
        "m_over_sqrt_W": round(mean_m / sqrt_W, 4),
        "dp_bits": dp_bits,
        "dp_mask_hex": hex(dp_mask),
        "instances": num_instances,
        "verified": verified,
        "mean_group_ops": round(mean_ops, 2),
        "theoretical_2sqrtW": round(2.0 * sqrt_W, 2),
        "ops_over_sqrt_W": round(mean_ops / sqrt_W, 4),
        "ops_over_2sqrtW": round(mean_ops / (2.0 * sqrt_W), 4),
    }


def fit_ols_slope(xs, ys):
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((xs[i] - mx) * (ys[i] - my) for i in range(n))
    den = sum((xs[i] - mx) ** 2 for i in range(n))
    slope = num / den
    intercept = my - slope * mx
    ss_tot = sum((ys[i] - my) ** 2 for i in range(n))
    ss_res = sum((ys[i] - (slope * xs[i] + intercept)) ** 2 for i in range(n))
    r2 = 1.0 - (ss_res / ss_tot if ss_tot > 0 else 0.0)
    return slope, r2


def main():
    t0 = time.perf_counter()
    p, c_off, b_coeff, r, trace_t, corn_v, G = certify_61bit_prime_order_curve()

    widths = [1 << 18, 1 << 20, 1 << 22, 1 << 24, 1 << 26]
    per_width = []
    total_instances = 0
    total_verified = 0

    for W in widths:
        row = solve_width_batch(G, p, r, W, num_instances=15)
        per_width.append(row)
        total_instances += row["instances"]
        total_verified += row["verified"]
        print(
            f"W=2^{row['log2_W']} (L={row['jump_table_len']}, m/sqrtW={row['m_over_sqrt_W']:.3f}, "
            f"theta={row['dp_mask_hex']}): verified={row['verified']}/{row['instances']} "
            f"mean_ops={row['mean_group_ops']:.1f} (2*sqrtW={row['theoretical_2sqrtW']:.1f}, "
            f"ops/sqrtW={row['ops_over_sqrt_W']:.4f})",
            file=sys.stderr,
        )

    xs = [math.log2(row["W"]) for row in per_width]
    ys = [math.log2(row["mean_group_ops"]) for row in per_width]
    slope, r2 = fit_ols_slope(xs, ys)
    pooled_ops_over_sqrt_W = sum(row["ops_over_sqrt_W"] for row in per_width) / len(per_width)
    elapsed_s = time.perf_counter() - t0

    all_ok = (
        total_instances == 75
        and total_verified == 75
        and elapsed_s < 45.0
        and 0.44 <= slope <= 0.56
    )

    print(
        f"T-7512 summary: p=2^61-{c_off} b={b_coeff} r={r} "
        f"verified={total_verified}/{total_instances} "
        f"mean_ops_over_sqrtW={pooled_ops_over_sqrt_W:.4f} "
        f"loglog_slope={slope:.5f} (R^2={r2:.5f}) elapsed={elapsed_s:.3f}s",
        file=sys.stderr,
    )

    result = {
        "ok": all_ok,
        "curve": {
            "equation": f"y^2 = x^3 + {b_coeff}",
            "p": p,
            "p_offset_from_2_61": c_off,
            "a": 0,
            "b": b_coeff,
            "r": r,
            "trace_t": trace_t,
            "cornacchia_v": corn_v,
            "generator_G": [G[0], G[1]],
        },
        "total_instances": total_instances,
        "total_verified": total_verified,
        "mean_ops_over_sqrt_W": round(pooled_ops_over_sqrt_W, 4),
        "mean_ops_over_2sqrt_W": round(pooled_ops_over_sqrt_W / 2.0, 4),
        "loglog_slope_ops_vs_W": round(slope, 5),
        "loglog_r2": round(r2, 5),
        "per_width": per_width,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

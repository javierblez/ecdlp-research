#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8961:
Negation-map BSGS (+/-P canonical x-key): exact sqrt(2) op-count reduction
over optimal standard BSGS.

Certifies strict 20-bit prime-order curve E/F_1000003 : y^2 = x^3 + 7
  p = 1000003, b = 7, prime r = 999007 (in [5e5, 2e6]), P = (2, 420807)
via Hasse-bound uniqueness (2*r > p + 1 + 2*sqrt(p)) + unreduced [r]P = O,
[r - 1]P = -P, and 5 additional random on-curve order checks.

Compares on 200 identical seeded random ECDLP targets k in [1, r - 1]:
  1. Optimal standard BSGS: M_std = floor(sqrt(r / 2)) = 706, baby table
     {j*P : 0 <= j < M_std}, giant step -M_std*P; expected total ops
     M_std + E[T_giant] ~= sqrt(2) * sqrt(r) ~= 1.4142 * sqrt(r).
  2. Optimal negation-map BSGS: M_neg = floor(sqrt(r) / 2) = 499, baby table
     indexed by canonical x(j*P) -> (j, y_parity) for 0 <= j <= M_neg,
     giant step -(2*M_neg + 1)*P, recovering k = (i*(2M+1) +/- j) mod r from
     the y-coordinate sign; expected total ops M_neg + E[T_giant] ~= 1.00 * sqrt(r).

Verifies 200/200 exact Q = [k]P recovery for both methods (400/400 total),
0 baby-step x-key collisions, and tests speedup >= 1.32x (theory sqrt(2)).

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON to stdout; summary
table and wall-clock timing go to stderr only.
"""
import json
import math
import random
import sys
import time

SEED = 8961
P_MOD = 1000003
CURVE_B = 7
ORDER_R = 999007
GEN_P = (2, 420807)
NUM_TRIALS = 200


def is_prime(n):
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


def ec_on_curve(pt):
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
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P_MOD)) % P_MOD
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P_MOD)) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def ec_mul(k, pt):
    """Unreduced binary double-and-add scalar multiplication."""
    if k == 0 or pt is None:
        return None
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    res = None
    acc = pt
    m = k
    while m > 0:
        if m & 1:
            res = ec_add(res, acc)
        acc = ec_add(acc, acc)
        m >>= 1
    return res


def build_std_table(m_std):
    """Build standard BSGS baby-step table {j*P: j} for 0 <= j < m_std."""
    table = {}
    cur = None
    ops = 0
    for j in range(m_std):
        table[cur] = j
        if j + 1 < m_std:
            cur = ec_add(cur, GEN_P)
            ops += 1
    # Giant step -m_std * P (one more add from (m_std - 1)*P)
    giant_pos = ec_add(cur, GEN_P)
    ops += 1
    giant_step = ec_neg(giant_pos)
    return table, giant_step, ops


def solve_std_bsgs(Q, table, giant_step, m_std):
    """Standard BSGS search returning (k_rec, giant_steps)."""
    cur = Q
    p_mod = P_MOD
    gx, gy = giant_step
    max_i = (ORDER_R // m_std) + 2
    for i in range(max_i):
        j = table.get(cur)
        if j is not None:
            return (i * m_std + j) % ORDER_R, i
        # Inline affine EC add cur + giant_step
        if cur is None:
            cur = giant_step
        else:
            x1, y1 = cur
            if x1 == gx:
                if (y1 + gy) % p_mod == 0:
                    cur = None
                else:
                    lam = (3 * x1 * x1 * pow(2 * y1, -1, p_mod)) % p_mod
                    x3 = (lam * lam - x1 - gx) % p_mod
                    y3 = (lam * (x1 - x3) - y1) % p_mod
                    cur = (x3, y3)
            else:
                lam = ((gy - y1) * pow(gx - x1, -1, p_mod)) % p_mod
                x3 = (lam * lam - x1 - gx) % p_mod
                y3 = (lam * (x1 - x3) - y1) % p_mod
                cur = (x3, y3)
    return None, max_i


def build_neg_table(m_neg):
    """Build negation-map BSGS baby-step table {x(j*P): (j, y(j*P))} for 0 <= j <= m_neg.

    Returns (table, giant_step, baby_ops, x_collisions).
    """
    table = {None: (0, None)}
    cur = None
    ops = 0
    x_collisions = 0
    for j in range(1, m_neg + 1):
        cur = ec_add(cur, GEN_P)
        ops += 1
        x_key = cur[0]
        if x_key in table:
            x_collisions += 1
        table[x_key] = (j, cur[1])
    # Giant step = -(2*m_neg + 1)*P = -(2*(m_neg*P) + P) (1 dbl + 1 add)
    w_pt = ec_add(ec_add(cur, cur), GEN_P)
    giant_step = ec_neg(w_pt)
    return table, giant_step, ops, x_collisions


def solve_neg_bsgs(Q, table, giant_step, m_neg):
    """Negation-map BSGS search with giant step W = 2*m_neg + 1.

    Starts at R_0 = Q (covering [-m_neg, +m_neg] mod r), stepping by -W*P.
    Disambiguates +j vs -j via a single integer check y == y_j (0 EC ops).
    Returns (k_rec, giant_steps).
    """
    w = 2 * m_neg + 1
    cur = Q
    p_mod = P_MOD
    gx, gy = giant_step
    max_i = (ORDER_R // w) + 3
    for i in range(max_i):
        key = None if cur is None else cur[0]
        hit = table.get(key)
        if hit is not None:
            j, y_j = hit
            if j == 0:
                return (i * w) % ORDER_R, i
            if cur[1] == y_j:
                return (i * w + j) % ORDER_R, i
            if (cur[1] + y_j) % p_mod == 0:
                return (i * w - j) % ORDER_R, i
        # Inline affine EC add cur + giant_step
        if cur is None:
            cur = giant_step
        else:
            x1, y1 = cur
            if x1 == gx:
                if (y1 + gy) % p_mod == 0:
                    cur = None
                else:
                    lam = (3 * x1 * x1 * pow(2 * y1, -1, p_mod)) % p_mod
                    x3 = (lam * lam - x1 - gx) % p_mod
                    y3 = (lam * (x1 - x3) - y1) % p_mod
                    cur = (x3, y3)
            else:
                lam = ((gy - y1) * pow(gx - x1, -1, p_mod)) % p_mod
                x3 = (lam * lam - x1 - gx) % p_mod
                y3 = (lam * (x1 - x3) - y1) % p_mod
                cur = (x3, y3)
    return None, max_i


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify strict 20-bit prime-order curve via Hasse uniqueness + unreduced order checks
    hasse_hi = P_MOD + 1 + 2 * math.isqrt(P_MOD)
    hasse_lo = P_MOD + 1 - 2 * math.isqrt(P_MOD)
    hasse_unique = (hasse_lo <= ORDER_R <= hasse_hi) and (2 * ORDER_R > hasse_hi)

    rng_cert = random.Random(SEED + 1)
    extra_pts_ok = True
    checked_pts = 0
    while checked_pts < 5:
        x = rng_cert.randrange(P_MOD)
        rhs = (x * x % P_MOD * x + CURVE_B) % P_MOD
        if pow(rhs, (P_MOD - 1) // 2, P_MOD) == 1:
            y = pow(rhs, (P_MOD + 1) // 4, P_MOD)
            pt = (x, y)
            if not (ec_on_curve(pt) and ec_mul(ORDER_R, pt) is None):
                extra_pts_ok = False
            checked_pts += 1

    curve_certified = (
        is_prime(P_MOD)
        and is_prime(ORDER_R)
        and 500000 <= ORDER_R <= 2000000
        and ORDER_R.bit_length() == 20
        and hasse_unique
        and ec_on_curve(GEN_P)
        and ec_mul(ORDER_R, GEN_P) is None
        and ec_mul(ORDER_R - 1, GEN_P) == ec_neg(GEN_P)
        and extra_pts_ok
    )
    if not curve_certified:
        violations += 1

    sqrt_r = math.sqrt(ORDER_R)
    m_std = math.isqrt(ORDER_R // 2)         # floor(sqrt(r/2)) = 706
    m_neg = math.isqrt(ORDER_R) // 2         # floor(sqrt(r)/2) = 499
    if m_std != int(math.floor(math.sqrt(ORDER_R / 2.0))):
        violations += 1
    if m_neg != int(math.floor(sqrt_r / 2.0)):
        violations += 1

    # 2. Build baby-step tables
    std_table, std_giant, std_baby_ops = build_std_table(m_std)
    neg_table, neg_giant, neg_baby_ops, neg_x_colls = build_neg_table(m_neg)
    if neg_x_colls != 0:
        violations += 1

    # 3. Generate 200 identical seeded random targets k in [1, r - 1]
    rng = random.Random(SEED)
    targets = []
    for _ in range(NUM_TRIALS):
        k = rng.randrange(1, ORDER_R)
        Q = ec_mul(k, GEN_P)
        if Q is None or not ec_on_curve(Q):
            violations += 1
        targets.append((k, Q))

    # 4. Run both BSGS methods on all 200 targets
    std_giants = []
    neg_giants = []
    std_verified = 0
    neg_verified = 0
    neg_beats_std_count = 0

    for k_true, Q in targets:
        k_s, g_s = solve_std_bsgs(Q, std_table, std_giant, m_std)
        if k_s == k_true and ec_mul(k_s, GEN_P) == Q:
            std_verified += 1
        else:
            violations += 1
        std_giants.append(g_s)

        k_n, g_n = solve_neg_bsgs(Q, neg_table, neg_giant, m_neg)
        if k_n == k_true and ec_mul(k_n, GEN_P) == Q:
            neg_verified += 1
        else:
            violations += 1
        neg_giants.append(g_n)

        if (m_neg + g_n) < (m_std + g_s):
            neg_beats_std_count += 1

    std_mean_giant = sum(std_giants) / NUM_TRIALS
    std_se_giant = math.sqrt(
        sum((x - std_mean_giant) ** 2 for x in std_giants) / (NUM_TRIALS - 1) / NUM_TRIALS
    )
    neg_mean_giant = sum(neg_giants) / NUM_TRIALS
    neg_se_giant = math.sqrt(
        sum((x - neg_mean_giant) ** 2 for x in neg_giants) / (NUM_TRIALS - 1) / NUM_TRIALS
    )

    std_total_ops = m_std + std_mean_giant
    neg_total_ops = m_neg + neg_mean_giant
    std_ops_over_sqrtr = std_total_ops / sqrt_r
    neg_ops_over_sqrtr = neg_total_ops / sqrt_r
    speedup_ratio = std_total_ops / neg_total_ops
    giant_only_ratio = std_mean_giant / neg_mean_giant
    table_size_ratio = len(std_table) / len(neg_table)

    # Exact theoretical baselines
    theo_std_giant = (ORDER_R / m_std - 1.0) / 2.0
    theo_neg_giant = (ORDER_R / (2 * m_neg + 1) - 1.0) / 2.0
    theo_std_total_over_sqrtr = (m_std + theo_std_giant) / sqrt_r
    theo_neg_total_over_sqrtr = (m_neg + theo_neg_giant) / sqrt_r
    theo_speedup = (m_std + theo_std_giant) / (m_neg + theo_neg_giant)

    speedup_ge_1p32 = (speedup_ratio >= 1.32)
    supported = (
        violations == 0
        and curve_certified
        and std_verified == NUM_TRIALS
        and neg_verified == NUM_TRIALS
        and neg_x_colls == 0
        and speedup_ge_1p32
    )

    out = {
        "task": "T-8961",
        "seed": SEED,
        "p": P_MOD,
        "curve_b": CURVE_B,
        "r": ORDER_R,
        "r_bits": ORDER_R.bit_length(),
        "gen_x": GEN_P[0],
        "gen_y": GEN_P[1],
        "curve_certified": curve_certified,
        "sqrt_r": round(sqrt_r, 4),
        "trials": NUM_TRIALS,
        "std_m": m_std,
        "std_table_size": len(std_table),
        "std_baby_ops": std_baby_ops,
        "std_mean_giant": round(std_mean_giant, 4),
        "std_se_giant": round(std_se_giant, 4),
        "std_total_ops": round(std_total_ops, 4),
        "std_ops_over_sqrtr": round(std_ops_over_sqrtr, 6),
        "std_theo_over_sqrtr": round(theo_std_total_over_sqrtr, 6),
        "std_verified": std_verified,
        "neg_m": m_neg,
        "neg_giant_width": 2 * m_neg + 1,
        "neg_table_size": len(neg_table),
        "neg_baby_ops": neg_baby_ops,
        "neg_x_collisions": neg_x_colls,
        "neg_mean_giant": round(neg_mean_giant, 4),
        "neg_se_giant": round(neg_se_giant, 4),
        "neg_total_ops": round(neg_total_ops, 4),
        "neg_ops_over_sqrtr": round(neg_ops_over_sqrtr, 6),
        "neg_theo_over_sqrtr": round(theo_neg_total_over_sqrtr, 6),
        "neg_verified": neg_verified,
        "speedup_ratio": round(speedup_ratio, 6),
        "theo_speedup_ratio": round(theo_speedup, 6),
        "sqrt2_ref": round(math.sqrt(2.0), 6),
        "giant_only_speedup": round(giant_only_ratio, 6),
        "table_size_ratio": round(table_size_ratio, 6),
        "neg_beats_std_trials": neg_beats_std_count,
        "speedup_ge_1p32_ok": speedup_ge_1p32,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print("=== T-8961 Standard BSGS vs. Negation-Map BSGS ===", file=sys.stderr)
    print(
        f"Curve E/F_{P_MOD}: y^2 = x^3 + {CURVE_B}, prime r = {ORDER_R} (20-bit), "
        f"sqrt(r) = {sqrt_r:.3f}, trials = {NUM_TRIALS}",
        file=sys.stderr,
    )
    print(
        "| Method | M | Table size | Mean giant steps | SE | Total M+E[T_g] | "
        "Total / sqrt(r) | Theory / sqrt(r) | Verified |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| Standard BSGS | {m_std} | {len(std_table)} | {std_mean_giant:.2f} | "
        f"{std_se_giant:.2f} | {std_total_ops:.2f} | {std_ops_over_sqrtr:.4f} | "
        f"{theo_std_total_over_sqrtr:.4f} | {std_verified}/{NUM_TRIALS} |",
        file=sys.stderr,
    )
    print(
        f"| Negation-map BSGS | {m_neg} | {len(neg_table)} | {neg_mean_giant:.2f} | "
        f"{neg_se_giant:.2f} | {neg_total_ops:.2f} | {neg_ops_over_sqrtr:.4f} | "
        f"{theo_neg_total_over_sqrtr:.4f} | {neg_verified}/{NUM_TRIALS} |",
        file=sys.stderr,
    )
    print(
        f"Elapsed: {elapsed:.4f}s | speedup={speedup_ratio:.4f}x "
        f"(theory={theo_speedup:.4f}x, sqrt(2)={math.sqrt(2):.4f}x, >=1.32) | "
        f"table_ratio={table_size_ratio:.4f}x | neg_wins={neg_beats_std_count}/{NUM_TRIALS} | "
        f"verdict={out['hypothesis_verdict']} | violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
T-8490 Verifier: Pippenger Bucket Multi-Scalar Multiplication (MSM) vs. Naive MSM
on secp256k1 (pure Python stdlib, deterministic, inline domain parameters).

Evaluates BOTH:
  - Suite A (128-bit scalars, n in {32, 64, 128, 256}, signed windows c in {3..7})
  - Suite B (256-bit scalars, n in {64, 128, 256, 512}, signed windows c in {3..9})

Verifies:
  1. Exact secp256k1 certification (G on curve, unreduced [n]G == O, [n-1]G == -G)
     and 512 deterministic independent hash-to-curve bases P_1..P_512.
  2. 100% exact affine curve-point equality MSM_Pipp(n, c) == MSM_naive(n) on every
     (suite, n, c) combination (20 Suite A + 28 Suite B = 48 full MSM comparisons).
  3. Exact point-addition counts, doubling counts, total group-op counts (adds+dbls),
     empirical optimal window c*(n), O(n / log n) scaling ratios, and direct test of
     the hypothesis's >6x (n=64) and >20x (n=512) quantitative reduction thresholds.
"""

import hashlib
import json
import math

# Exact secp256k1 parameters (SEC 2 v2, p == 3 mod 4)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0
B = 7
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

SQRT_EXP = (P + 1) // 4
SEED_TAG = b"T-8490-pippenger-msm-v1"

SUITE_A_NS = (32, 64, 128, 256)
SUITE_A_CS = (3, 4, 5, 6, 7)

SUITE_B_NS = (64, 128, 256, 512)
SUITE_B_CS = (3, 4, 5, 6, 7, 8, 9)


def is_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def affine_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def jac_to_affine(pt):
    if pt is None:
        return None
    x, y, z = pt
    if z == 0:
        return None
    z_inv = pow(z, P - 2, P)
    z2 = (z_inv * z_inv) % P
    z3 = (z2 * z_inv) % P
    return ((x * z2) % P, (y * z3) % P)


def jac_double(pt):
    """Exact Jacobian doubling for y^2 = x^3 + 7 (a = 0)."""
    if pt is None:
        return None
    x1, y1, z1 = pt
    if y1 == 0 or z1 == 0:
        return None
    y1_sq = (y1 * y1) % P
    s = (4 * x1 * y1_sq) % P
    m = (3 * x1 * x1) % P
    x3 = (m * m - 2 * s) % P
    y1_4 = (y1_sq * y1_sq) % P
    y3 = (m * (s - x3) - 8 * y1_4) % P
    z3 = (2 * y1 * z1) % P
    return (x3, y3, z3)


def jac_add_affine(pt, q_aff):
    """Exact mixed Jacobian + affine addition on y^2 = x^3 + 7."""
    if q_aff is None:
        return pt
    x2, y2 = q_aff
    if pt is None:
        return (x2, y2, 1)
    x1, y1, z1 = pt
    if z1 == 0:
        return (x2, y2, 1)
    z1z1 = (z1 * z1) % P
    u2 = (x2 * z1z1) % P
    s2 = (y2 * z1 % P) * z1z1 % P
    h = (u2 - x1) % P
    r = (s2 - y1) % P
    if h == 0:
        if r == 0:
            return jac_double(pt)
        return None
    hh = (h * h) % P
    hhh = (h * hh) % P
    v = (x1 * hh) % P
    x3 = (r * r - hhh - 2 * v) % P
    y3 = (r * (v - x3) - y1 * hhh) % P
    z3 = (z1 * h) % P
    return (x3, y3, z3)


def jac_add(p1, p2):
    """Exact Jacobian + Jacobian addition on y^2 = x^3 + 7."""
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1, z1 = p1
    x2, y2, z2 = p2
    if z1 == 0:
        return p2
    if z2 == 0:
        return p1
    z1z1 = (z1 * z1) % P
    z2z2 = (z2 * z2) % P
    u1 = (x1 * z2z2) % P
    u2 = (x2 * z1z1) % P
    s1 = (y1 * z2 % P) * z2z2 % P
    s2 = (y2 * z1 % P) * z1z1 % P
    h = (u2 - u1) % P
    r = (s2 - s1) % P
    if h == 0:
        if r == 0:
            return jac_double(p1)
        return None
    hh = (h * h) % P
    hhh = (h * hh) % P
    v = (u1 * hh) % P
    x3 = (r * r - hhh - 2 * v) % P
    y3 = (r * (v - x3) - s1 * hhh) % P
    z3 = ((z1 * z2) % P * h) % P
    return (x3, y3, z3)


def scalar_mul_binary_jac(k, base_aff):
    """
    Unreduced MSB-first binary double-and-add (Jacobian-affine).
    Never reduces k mod n. Returns (jac_point, adds, dbls).
    """
    if k == 0 or base_aff is None:
        return None, 0, 0
    if k < 0:
        k = -k
        base_aff = affine_neg(base_aff)
    bits = k.bit_length()
    acc = (base_aff[0], base_aff[1], 1)
    adds = 0
    dbls = 0
    for i in range(bits - 2, -1, -1):
        acc = jac_double(acc)
        dbls += 1
        if (k >> i) & 1:
            acc = jac_add_affine(acc, base_aff)
            adds += 1
    return acc, adds, dbls


def generate_bases(count, tag):
    """Deterministically generate `count` affine bases on secp256k1 via try-and-increment."""
    bases = []
    seen_x = set()
    ctr = 0
    while len(bases) < count:
        h = hashlib.sha256(tag + b"-base-" + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        x = int.from_bytes(h, "big") % P
        if x in seen_x:
            continue
        rhs = (pow(x, 3, P) + B) % P
        y = pow(rhs, SQRT_EXP, P)
        if (y * y) % P == rhs and y != 0:
            if y & 1:
                y = P - y
            seen_x.add(x)
            bases.append((x, y))
    return bases


def generate_scalars(count, bit_len, tag):
    """Deterministically generate `count` uniform `bit_len`-bit scalars in [1, min(2^bit_len, N)-1]."""
    bound = min(1 << bit_len, N)
    mask = (1 << bit_len) - 1
    scalars = []
    ctr = 0
    while len(scalars) < count:
        h = hashlib.sha256(tag + f"-s{bit_len}-".encode() + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        cand = int.from_bytes(h, "big") & mask
        if 1 <= cand < bound:
            scalars.append(cand)
    return scalars


def naive_msm_prefix(bases, scalars, sizes):
    """
    Compute naive MSM sum_{i=0}^{n-1} [k_i] P_i for each n in sorted `sizes`
    using individual binary double-and-add + Jacobian accumulation.
    Returns dict n -> (affine_pt, adds, dbls).
    """
    max_n = max(sizes)
    size_set = set(sizes)
    acc = None
    total_adds = 0
    total_dbls = 0
    results = {}
    for idx in range(max_n):
        pt_jac, a_cnt, d_cnt = scalar_mul_binary_jac(scalars[idx], bases[idx])
        total_adds += a_cnt
        total_dbls += d_cnt
        if pt_jac is not None:
            if acc is None:
                acc = pt_jac
            else:
                acc = jac_add(acc, pt_jac)
                total_adds += 1
        cur_n = idx + 1
        if cur_n in size_set:
            results[cur_n] = (jac_to_affine(acc), total_adds, total_dbls)
    return results


def signed_window_digits(k, c, num_windows):
    """
    Signed base-2^c representation of non-negative k with digits in [-2^(c-1), 2^(c-1)].
    Exact invariant: sum(d[w] * 2^(c*w)) == k.
    """
    base = 1 << c
    half = 1 << (c - 1)
    mask = base - 1
    digits = [0] * num_windows
    x = k
    for w in range(num_windows):
        if x == 0:
            break
        d = x & mask
        x >>= c
        if d >= half:
            d -= base
            x += 1
        digits[w] = d
    if x != 0:
        digits.append(x)
    return digits


def pippenger_msm_signed(bases, neg_bases, scalars, bit_len, c):
    """
    Exact Pippenger bucket MSM with signed windows of width c.
    Buckets indexed 1..2^(c-1). Counts every genuine curve addition (excluding
    free empty-bucket initialization) and every Jacobian doubling.
    Returns (affine_pt, adds, dbls, n_windows).
    """
    n_windows = (bit_len + c) // c  # includes potential top signed carry bit
    num_buckets = 1 << (c - 1)

    # Pre-recode all scalars into signed c-bit windows
    all_digits = [signed_window_digits(k, c, n_windows) for k in scalars]
    actual_windows = max(len(d) for d in all_digits)

    adds = 0
    dbls = 0
    total = None

    for w in range(actual_windows - 1, -1, -1):
        # Shift accumulated total left by c bits (Horner's rule)
        if total is not None:
            for _ in range(c):
                total = jac_double(total)
                dbls += 1

        # Bucket accumulation (mixed Jacobian + affine)
        buckets = [None] * (num_buckets + 1)
        for i, digs in enumerate(all_digits):
            if w >= len(digs):
                continue
            d = digs[w]
            if d == 0:
                continue
            if d > 0:
                idx = d
                pt_aff = bases[i]
            else:
                idx = -d
                pt_aff = neg_bases[i]
            cur = buckets[idx]
            if cur is None:
                buckets[idx] = (pt_aff[0], pt_aff[1], 1)
            else:
                buckets[idx] = jac_add_affine(cur, pt_aff)
                adds += 1

        # Bucket reduction: sum_{b=1}^{L} b * B[b] via running suffix sum
        running = None
        win_sum = None
        for b in range(num_buckets, 0, -1):
            bkt = buckets[b]
            if bkt is not None:
                if running is None:
                    running = bkt
                else:
                    running = jac_add(running, bkt)
                    adds += 1
            if running is not None:
                if win_sum is None:
                    win_sum = running
                else:
                    win_sum = jac_add(win_sum, running)
                    adds += 1

        # Add window sum to total
        if win_sum is not None:
            if total is None:
                total = win_sum
            else:
                total = jac_add(total, win_sum)
                adds += 1

    return jac_to_affine(total), adds, dbls, actual_windows


def main():
    violations = 0

    # 1. Domain certification (unreduced binary ladder)
    g_on_curve = is_on_curve(G)
    nG_jac, _, _ = scalar_mul_binary_jac(N, G)
    nm1G_jac, _, _ = scalar_mul_binary_jac(N - 1, G)
    order_nG_is_O = (jac_to_affine(nG_jac) is None)
    order_nm1G_is_negG = (jac_to_affine(nm1G_jac) == affine_neg(G))
    for ok in (g_on_curve, order_nG_is_O, order_nm1G_is_negG):
        if not ok:
            violations += 1

    # Generate 512 deterministic secp256k1 affine bases + negatives
    bases = generate_bases(512, SEED_TAG)
    neg_bases = [affine_neg(pt) for pt in bases]
    all_bases_on_curve = all(is_on_curve(pt) for pt in bases)
    if not all_bases_on_curve:
        violations += 1

    scalars_128 = generate_scalars(256, 128, SEED_TAG)
    scalars_256 = generate_scalars(512, 256, SEED_TAG)

    out = {
        "task": "T-8490",
        "curve": "secp256k1",
        "g_on_curve": g_on_curve,
        "order_nG_is_O": order_nG_is_O,
        "order_nm1G_is_negG": order_nm1G_is_negG,
        "all_bases_on_curve": all_bases_on_curve,
        "num_bases": len(bases),
    }

    # 2. Suite A: 128-bit scalars, n in {32, 64, 128, 256}, c in {3..7}
    naive_a = naive_msm_prefix(bases, scalars_128, SUITE_A_NS)
    a_checks = 0
    a_matches = 0
    a_best_add_speedups = []
    a_best_tot_speedups = []

    for n in SUITE_A_NS:
        ref_pt, n_adds, n_dbls = naive_a[n]
        n_tot = n_adds + n_dbls
        if not is_on_curve(ref_pt):
            violations += 1
        best_c_adds = None
        best_adds = None
        best_c_tot = None
        best_tot = None
        best_tot_dbls = None

        sub_bases = bases[:n]
        sub_neg = neg_bases[:n]
        sub_scalars = scalars_128[:n]

        for c in SUITE_A_CS:
            pt, p_adds, p_dbls, _ = pippenger_msm_signed(sub_bases, sub_neg, sub_scalars, 128, c)
            a_checks += 1
            if pt == ref_pt and is_on_curve(pt):
                a_matches += 1
            else:
                violations += 1
            p_tot = p_adds + p_dbls
            if best_adds is None or p_adds < best_adds:
                best_adds = p_adds
                best_c_adds = c
            if best_tot is None or p_tot < best_tot:
                best_tot = p_tot
                best_c_tot = c
                best_tot_dbls = p_dbls

        add_spd = n_adds / best_adds
        tot_spd = n_tot / best_tot
        a_best_add_speedups.append(add_spd)
        a_best_tot_speedups.append(tot_spd)

        out[f"b128_n{n}_naive_adds"] = n_adds
        out[f"b128_n{n}_naive_dbls"] = n_dbls
        out[f"b128_n{n}_opt_c"] = best_c_adds
        out[f"b128_n{n}_pipp_adds"] = best_adds
        out[f"b128_n{n}_pipp_dbls"] = best_tot_dbls
        out[f"b128_n{n}_add_speedup"] = round(add_spd, 4)
        out[f"b128_n{n}_tot_speedup"] = round(tot_spd, 4)

    # 3. Suite B: 256-bit scalars, n in {64, 128, 256, 512}, c in {3..9}
    naive_b = naive_msm_prefix(bases, scalars_256, SUITE_B_NS)
    b_checks = 0
    b_matches = 0
    b_best_add_speedups = []
    b_best_tot_speedups = []

    for n in SUITE_B_NS:
        ref_pt, n_adds, n_dbls = naive_b[n]
        n_tot = n_adds + n_dbls
        if not is_on_curve(ref_pt):
            violations += 1
        best_c_adds = None
        best_adds = None
        best_c_tot = None
        best_tot = None
        best_tot_dbls = None

        sub_bases = bases[:n]
        sub_neg = neg_bases[:n]
        sub_scalars = scalars_256[:n]

        for c in SUITE_B_CS:
            pt, p_adds, p_dbls, _ = pippenger_msm_signed(sub_bases, sub_neg, sub_scalars, 256, c)
            b_checks += 1
            if pt == ref_pt and is_on_curve(pt):
                b_matches += 1
            else:
                violations += 1
            p_tot = p_adds + p_dbls
            if best_adds is None or p_adds < best_adds:
                best_adds = p_adds
                best_c_adds = c
            if best_tot is None or p_tot < best_tot:
                best_tot = p_tot
                best_c_tot = c
                best_tot_dbls = p_dbls

        # Also evaluate the hypothesis's literal formula ceil(256/c)*(n + 2^(c+1)) at best c
        hyp_formula_best = min(math.ceil(256 / c) * (n + (1 << (c + 1))) for c in SUITE_B_CS)
        add_spd = n_adds / best_adds
        tot_spd = n_tot / best_tot
        b_best_add_speedups.append(add_spd)
        b_best_tot_speedups.append(tot_spd)

        out[f"b256_n{n}_naive_adds"] = n_adds
        out[f"b256_n{n}_naive_dbls"] = n_dbls
        out[f"b256_n{n}_opt_c"] = best_c_adds
        out[f"b256_n{n}_pipp_adds"] = best_adds
        out[f"b256_n{n}_pipp_dbls"] = best_tot_dbls
        out[f"b256_n{n}_hyp_formula_adds"] = hyp_formula_best
        out[f"b256_n{n}_add_speedup"] = round(add_spd, 4)
        out[f"b256_n{n}_tot_speedup"] = round(tot_spd, 4)

    # Check monotone O(n / log n) scaling and hypothesis quantitative thresholds
    a_scaling_monotone = all(
        a_best_add_speedups[i] < a_best_add_speedups[i + 1]
        for i in range(len(a_best_add_speedups) - 1)
    )
    b_scaling_monotone = all(
        b_best_add_speedups[i] < b_best_add_speedups[i + 1]
        for i in range(len(b_best_add_speedups) - 1)
    )

    # Exact hypothesis threshold checks at 256-bit n=64 (>6x) and n=512 (>20x)
    n64_add_gt_6x = out["b256_n64_add_speedup"] > 6.0
    n512_add_gt_20x = out["b256_n512_add_speedup"] > 20.0
    n64_tot_gt_6x = out["b256_n64_tot_speedup"] > 6.0
    n512_tot_gt_20x = out["b256_n512_tot_speedup"] > 20.0

    # Exact algebraic upper bounds: adds-only <= c/2, total-ops <= 3c/2
    c_opt_512 = out["b256_n512_opt_c"]
    theo_max_add_spd_512 = c_opt_512 / 2.0
    theo_max_tot_spd_512 = 1.5 * c_opt_512

    out["suite_a_checks"] = a_checks
    out["suite_a_matches"] = a_matches
    out["suite_b_checks"] = b_checks
    out["suite_b_matches"] = b_matches
    out["total_msm_checks"] = a_checks + b_checks
    out["total_msm_matches"] = a_matches + b_matches
    out["suite_a_scaling_monotone"] = a_scaling_monotone
    out["suite_b_scaling_monotone"] = b_scaling_monotone
    out["b256_n64_add_gt_6x"] = n64_add_gt_6x
    out["b256_n512_add_gt_20x"] = n512_add_gt_20x
    out["b256_n64_tot_gt_6x"] = n64_tot_gt_6x
    out["b256_n512_tot_gt_20x"] = n512_tot_gt_20x
    out["b256_n512_theo_ceil_add_spd"] = round(theo_max_add_spd_512, 4)
    out["b256_n512_theo_ceil_tot_spd"] = round(theo_max_tot_spd_512, 4)
    out["violations"] = violations
    out["exact_equivalence_100pct"] = (a_matches == a_checks and b_matches == b_checks and violations == 0)
    out["hypothesis_quant_thresholds_met"] = (n64_add_gt_6x and n512_add_gt_20x) or (n64_tot_gt_6x and n512_tot_gt_20x)

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

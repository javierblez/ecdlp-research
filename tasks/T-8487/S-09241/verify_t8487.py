#!/usr/bin/env python3
"""
T-8487 Verifier: Width-w NAF (NAF_w) Recoding & Windowed Jacobian-Affine
Scalar Multiplication on secp256k1 (pure Python stdlib, deterministic, inline).

Checks:
  1. Exact inline secp256k1 parameters (p, a=0, b=7, n, G), G on curve,
     unreduced binary ladder [n]G == O (no k %= n), and [n-1]G == -G.
  2. Across N_SCALARS = 500 deterministic SHA-256-derived 256-bit scalars
     k in [1, n-1] for each w in {2, 3, 4, 5, 6}:
       (a) Exact value reconstruction: sum(d_i * 2^i) == k, odd digits |d_i| < 2^(w-1).
       (b) Non-adjacency invariant: at most 1 nonzero digit in any w consecutive positions.
       (c) Empirical nonzero density vs 1/(w+1) (tolerance +-0.008), and density/addition
           ratio vs binary NAF (w=2) compared to (w+1)/3.
       (d) Total scalar-multiplication addition cost: precomputation (2^(w-2) - 1)
           plus online additions, checking unique optimum w* = 5 and >= 45% savings
           over binary double-and-add.
  3. Across N_EC_SCALARS = 50 deterministic 256-bit scalars (plus edge cases),
     exact affine curve-point equality [k]_{NAF_w} G == [k]_{bin} G for every
     w in {2, 3, 4, 5, 6}, with exact online/precomp addition and doubling counts.
"""

import hashlib
import json

# Exact secp256k1 domain parameters (SEC 2 v2)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0
B = 7
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

WIDTHS = (2, 3, 4, 5, 6)
N_SCALARS = 500
N_EC_SCALARS = 50
DENSITY_TOL = 0.008
MIN_SAVINGS_PCT = 45.0
SEED_TAG = b"T-8487-secp256k1-nafw-v1"


def is_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def affine_neg(pt):
    if pt is None:
        return None
    x, y = pt
    return (x, (-y) % P)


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


def scalar_mul_binary(k, base_aff):
    """
    Unreduced MSB-first binary double-and-add (Jacobian-affine).
    Never reduces k mod n so [n]G = O is genuinely tested.
    Returns (affine_point, online_adds, online_dbls).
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
    return jac_to_affine(acc), adds, dbls


def naf_w(k, w):
    """Compute exact width-w Non-Adjacent Form (LSB first) of non-negative k."""
    if k == 0:
        return [0]
    digits = []
    two_w = 1 << w
    half = 1 << (w - 1)
    mask = two_w - 1
    x = k
    while x > 0:
        if x & 1:
            d = x & mask
            if d >= half:
                d -= two_w
            x -= d
            digits.append(d)
        else:
            digits.append(0)
        x >>= 1
    return digits


def check_naf_invariants(k, w, digits):
    """Return (reconstruct_ok, digit_range_ok, non_adj_ok)."""
    # (a) Exact value reconstruction
    val = 0
    for i, d in enumerate(digits):
        if d:
            val += d << i
    reconstruct_ok = (val == k)

    # Odd nonzero digits with |d| < 2^(w-1)
    bound = 1 << (w - 1)
    digit_range_ok = True
    for d in digits:
        if d != 0:
            if (d & 1) == 0 or abs(d) >= bound:
                digit_range_ok = False
                break

    # (b) w-non-adjacency: at most 1 nonzero digit in any w consecutive positions
    non_adj_ok = True
    last_nz = -w
    for i, d in enumerate(digits):
        if d != 0:
            if i - last_nz < w:
                non_adj_ok = False
                break
            last_nz = i
    return reconstruct_ok, digit_range_ok, non_adj_ok


def precompute_odd_multiples(base_aff, w):
    """
    Precompute affine table {1: G, 3: 3G, ..., (2^(w-1)-1): (2^(w-1)-1)G}.
    Cost: for w == 2, 0 adds and 0 dbls; for w >= 3, 1 doubling (2G) and
    2^(w-2) - 1 additions. Uses Montgomery batch inversion for affine conversion.
    Returns (pos_table, neg_table, precomp_adds, precomp_dbls).
    """
    max_odd = (1 << (w - 1)) - 1
    pos = {1: base_aff}
    neg = {1: affine_neg(base_aff)}
    if max_odd == 1:
        return pos, neg, 0, 0

    two_g_jac = jac_double((base_aff[0], base_aff[1], 1))
    two_g_aff = jac_to_affine(two_g_jac)
    precomp_dbls = 1
    precomp_adds = 0

    jac_pts = []
    odds = []
    cur = (base_aff[0], base_aff[1], 1)
    for odd in range(3, max_odd + 1, 2):
        cur = jac_add_affine(cur, two_g_aff)
        precomp_adds += 1
        jac_pts.append(cur)
        odds.append(odd)

    # Batch inversion of Z coordinates to convert Jacobian -> affine
    n_pts = len(jac_pts)
    prefix = [1] * n_pts
    acc_z = 1
    for idx, pt in enumerate(jac_pts):
        prefix[idx] = acc_z
        acc_z = (acc_z * pt[2]) % P
    inv_all = pow(acc_z, P - 2, P)
    for idx in range(n_pts - 1, -1, -1):
        x, y, z = jac_pts[idx]
        z_inv = (inv_all * prefix[idx]) % P
        inv_all = (inv_all * z) % P
        z2 = (z_inv * z_inv) % P
        z3 = (z2 * z_inv) % P
        aff = ((x * z2) % P, (y * z3) % P)
        odd = odds[idx]
        pos[odd] = aff
        neg[odd] = affine_neg(aff)

    return pos, neg, precomp_adds, precomp_dbls


def scalar_mul_nafw(k, w, base_aff, precomp=None):
    """
    Windowed Jacobian-affine scalar multiplication using exact NAF_w(k).
    Returns (affine_point, online_adds, online_dbls, precomp_adds, precomp_dbls, digits).
    """
    if precomp is None:
        pos_tbl, neg_tbl, pre_adds, pre_dbls = precompute_odd_multiples(base_aff, w)
    else:
        pos_tbl, neg_tbl, pre_adds, pre_dbls = precomp

    digits = naf_w(k, w)
    # Strip any trailing zeros (none produced for k > 0)
    top = len(digits) - 1
    while top > 0 and digits[top] == 0:
        top -= 1
    d_top = digits[top]
    if d_top == 0:
        return None, 0, 0, pre_adds, pre_dbls, digits
    init_aff = pos_tbl[d_top] if d_top > 0 else neg_tbl[-d_top]
    acc = (init_aff[0], init_aff[1], 1)
    online_adds = 0
    online_dbls = 0
    for i in range(top - 1, -1, -1):
        acc = jac_double(acc)
        online_dbls += 1
        d = digits[i]
        if d > 0:
            acc = jac_add_affine(acc, pos_tbl[d])
            online_adds += 1
        elif d < 0:
            acc = jac_add_affine(acc, neg_tbl[-d])
            online_adds += 1
    return jac_to_affine(acc), online_adds, online_dbls, pre_adds, pre_dbls, digits


def generate_scalars(count, tag):
    """Deterministically generate `count` uniform scalars in [1, n-1] via SHA-256 rejection."""
    scalars = []
    ctr = 0
    while len(scalars) < count:
        digest = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        cand = int.from_bytes(digest, "big")
        if 1 <= cand < N:
            scalars.append(cand)
    return scalars


def main():
    violations = 0

    # 1. Domain parameter certification (unreduced binary ladder)
    g_on_curve = is_on_curve(G)
    if not g_on_curve:
        violations += 1
    nG, nG_adds, nG_dbls = scalar_mul_binary(N, G)
    order_nG_is_O = (nG is None)
    if not order_nG_is_O:
        violations += 1
    nm1G, _, _ = scalar_mul_binary(N - 1, G)
    order_nm1G_is_negG = (nm1G == affine_neg(G))
    if not order_nm1G_is_negG:
        violations += 1

    # 2. Generate 500 deterministic 256-bit scalars k in [1, n-1]
    scalars = generate_scalars(N_SCALARS, SEED_TAG)

    # Binary double-and-add exact operation counts across all 500 scalars
    bin_500_adds = []
    bin_500_dbls = []
    bin_500_bitlen = []
    for k in scalars:
        bl = k.bit_length()
        hw = k.bit_count()
        bin_500_bitlen.append(bl)
        bin_500_adds.append(hw - 1)
        bin_500_dbls.append(bl - 1)
    bin_mean_adds_500 = sum(bin_500_adds) / N_SCALARS
    bin_mean_dbls_500 = sum(bin_500_dbls) / N_SCALARS
    mean_bitlen_500 = sum(bin_500_bitlen) / N_SCALARS

    out = {
        "task": "T-8487",
        "curve": "secp256k1",
        "p_hex": hex(P),
        "n_hex": hex(N),
        "gx_hex": hex(GX),
        "gy_hex": hex(GY),
        "g_on_curve": g_on_curve,
        "order_nG_is_O": order_nG_is_O,
        "order_nm1G_is_negG": order_nm1G_is_negG,
        "n_scalars_recoding": N_SCALARS,
        "n_scalars_ec_eq": N_EC_SCALARS,
        "mean_bitlen_500": round(mean_bitlen_500, 4),
        "bin_mean_adds_500": round(bin_mean_adds_500, 4),
        "bin_mean_dbls_500": round(bin_mean_dbls_500, 4),
    }

    # Precompute odd-multiple tables for each width and verify every table entry on curve
    precomps = {}
    precomp_table_ok = True
    for w in WIDTHS:
        pos_tbl, neg_tbl, pre_adds, pre_dbls = precompute_odd_multiples(G, w)
        expected_pre_adds = (1 << (w - 2)) - 1
        expected_pre_dbls = 0 if w == 2 else 1
        if pre_adds != expected_pre_adds or pre_dbls != expected_pre_dbls:
            precomp_table_ok = False
            violations += 1
        for odd, pt in pos_tbl.items():
            if not is_on_curve(pt) or not is_on_curve(neg_tbl[odd]):
                precomp_table_ok = False
                violations += 1
        precomps[w] = (pos_tbl, neg_tbl, pre_adds, pre_dbls)
    out["precomp_table_ok"] = precomp_table_ok

    # Evaluate NAF_w recoding across all 500 scalars for w in {2, 3, 4, 5, 6}
    total_reconstruct_ok = 0
    total_digit_range_ok = 0
    total_non_adj_ok = 0
    all_density_within_tol = True
    mean_total_adds_by_w = {}
    mean_online_adds_by_w = {}
    mean_density_by_w = {}

    for w in WIDTHS:
        rec_ok = 0
        rng_ok = 0
        nadj_ok = 0
        total_digits = 0
        total_nz = 0
        online_adds_sum = 0
        online_dbls_sum = 0

        for k in scalars:
            digs = naf_w(k, w)
            r_ok, d_ok, na_ok = check_naf_invariants(k, w, digs)
            if r_ok:
                rec_ok += 1
            else:
                violations += 1
            if d_ok:
                rng_ok += 1
            else:
                violations += 1
            if na_ok:
                nadj_ok += 1
            else:
                violations += 1
            nz = sum(1 for d in digs if d != 0)
            total_digits += len(digs)
            total_nz += nz
            online_adds_sum += nz - 1
            online_dbls_sum += len(digs) - 1

        total_reconstruct_ok += rec_ok
        total_digit_range_ok += rng_ok
        total_non_adj_ok += nadj_ok

        emp_density = total_nz / total_digits
        theo_density = 1.0 / (w + 1)
        density_err = abs(emp_density - theo_density)
        if density_err > DENSITY_TOL:
            all_density_within_tol = False
            violations += 1

        pre_adds = (1 << (w - 2)) - 1
        pre_dbls = 0 if w == 2 else 1
        mean_online_adds = online_adds_sum / N_SCALARS
        mean_online_dbls = online_dbls_sum / N_SCALARS
        mean_total_adds = pre_adds + mean_online_adds
        mean_total_dbls = pre_dbls + mean_online_dbls
        savings_vs_bin_pct = 100.0 * (1.0 - mean_total_adds / bin_mean_adds_500)

        mean_total_adds_by_w[w] = mean_total_adds
        mean_online_adds_by_w[w] = mean_online_adds
        mean_density_by_w[w] = emp_density

        out[f"w{w}_reconstruct_ok"] = rec_ok
        out[f"w{w}_non_adj_ok"] = nadj_ok
        out[f"w{w}_emp_density"] = round(emp_density, 6)
        out[f"w{w}_theo_density"] = round(theo_density, 6)
        out[f"w{w}_density_abs_err"] = round(density_err, 6)
        out[f"w{w}_precomp_adds"] = pre_adds
        out[f"w{w}_mean_online_adds"] = round(mean_online_adds, 4)
        out[f"w{w}_mean_total_adds"] = round(mean_total_adds, 4)
        out[f"w{w}_mean_total_dbls"] = round(mean_total_dbls, 4)
        out[f"w{w}_savings_vs_bin_pct"] = round(savings_vs_bin_pct, 3)

    # Compare online addition reduction vs binary NAF (w=2) to theoretical (w+1)/3
    for w in WIDTHS:
        emp_ratio_vs_naf2 = mean_online_adds_by_w[2] / mean_online_adds_by_w[w]
        theo_ratio_vs_naf2 = (w + 1) / 3.0
        out[f"w{w}_online_ratio_vs_naf2"] = round(emp_ratio_vs_naf2, 4)
        out[f"w{w}_theo_ratio_vs_naf2"] = round(theo_ratio_vs_naf2, 4)

    # Check unique optimum w* = 5 and >= 45% savings vs binary double-and-add
    optimal_w = min(WIDTHS, key=lambda w: mean_total_adds_by_w[w])
    w5_savings_pct = out["w5_savings_vs_bin_pct"]
    optimal_is_5 = (optimal_w == 5)
    savings_meets_45pct = (w5_savings_pct >= MIN_SAVINGS_PCT)
    if not optimal_is_5:
        violations += 1
    if not savings_meets_45pct:
        violations += 1

    # 3. Exact elliptic-curve point equality [k]_{NAF_w} G == [k]_{bin} G on 50 scalars
    ec_scalars = scalars[:N_EC_SCALARS]
    bin_ec_pts = []
    bin_ec_adds = 0
    bin_ec_dbls = 0
    for k in ec_scalars:
        pt, a_cnt, d_cnt = scalar_mul_binary(k, G)
        if not is_on_curve(pt):
            violations += 1
        bin_ec_pts.append(pt)
        bin_ec_adds += a_cnt
        bin_ec_dbls += d_cnt

    ec_total_checks = 0
    ec_total_matches = 0
    for w in WIDTHS:
        matches = 0
        w_online_adds = 0
        w_online_dbls = 0
        pre_adds = precomps[w][2]
        pre_dbls = precomps[w][3]
        for idx, k in enumerate(ec_scalars):
            pt_w, o_adds, o_dbls, _, _, _ = scalar_mul_nafw(k, w, G, precomp=precomps[w])
            ec_total_checks += 1
            if pt_w == bin_ec_pts[idx] and is_on_curve(pt_w):
                matches += 1
                ec_total_matches += 1
            else:
                violations += 1
            w_online_adds += o_adds
            w_online_dbls += o_dbls
        out[f"w{w}_ec50_matches"] = matches
        out[f"w{w}_ec50_mean_online_adds"] = round(w_online_adds / N_EC_SCALARS, 4)
        out[f"w{w}_ec50_mean_total_adds"] = round(pre_adds + w_online_adds / N_EC_SCALARS, 4)
        out[f"w{w}_ec50_mean_total_dbls"] = round(pre_dbls + w_online_dbls / N_EC_SCALARS, 4)

    # Edge-case scalar checks: 1, 2, 3, (1<<255)-1, n-1
    edge_scalars = [1, 2, 3, (1 << 255) - 1, N - 1]
    edge_checks = 0
    edge_matches = 0
    for k in edge_scalars:
        ref_pt, _, _ = scalar_mul_binary(k, G)
        for w in WIDTHS:
            pt_w, _, _, _, _, digs = scalar_mul_nafw(k, w, G, precomp=precomps[w])
            r_ok, d_ok, na_ok = check_naf_invariants(k, w, digs)
            edge_checks += 1
            if pt_w == ref_pt and r_ok and d_ok and na_ok:
                edge_matches += 1
            else:
                violations += 1

    out["bin_ec50_mean_adds"] = round(bin_ec_adds / N_EC_SCALARS, 4)
    out["bin_ec50_mean_dbls"] = round(bin_ec_dbls / N_EC_SCALARS, 4)
    out["total_reconstruct_ok"] = total_reconstruct_ok
    out["total_digit_range_ok"] = total_digit_range_ok
    out["total_non_adj_ok"] = total_non_adj_ok
    out["all_density_within_tol"] = all_density_within_tol
    out["optimal_w"] = optimal_w
    out["optimal_is_5"] = optimal_is_5
    out["w5_savings_meets_45pct"] = savings_meets_45pct
    out["ec50_total_checks"] = ec_total_checks
    out["ec50_total_matches"] = ec_total_matches
    out["edge_checks"] = edge_checks
    out["edge_matches"] = edge_matches
    out["violations"] = violations
    out["hypothesis_supported"] = (
        violations == 0
        and all_density_within_tol
        and optimal_is_5
        and savings_meets_45pct
        and ec_total_matches == ec_total_checks
    )

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

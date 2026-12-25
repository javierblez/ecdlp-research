#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8916:
GLV + Joint Sparse Form (JSF) scalar multiplication op-count reduction
(> 40% vs. 2-NAF) on secp256k1.

Certifies exact secp256k1 curve and endomorphism phi(x, y) = (beta*x, y) = [lam]G
using strictly unreduced binary double-and-add (never k %= n), derives the half-EEA
GLV lattice basis (|det| = n), and runs Babai GLV decomposition, standard 2-NAF,
and Solinas's Joint Sparse Form (JSF) across 5,000 uniform random 256-bit scalars
k in [1, n - 1] (SEED = 8916). Verifies 100% exact integer reconstruction + NAF/JSF
invariants on all 5,000 scalars and 100% exact curve agreement on 50 full secp256k1
evaluations. Emits flat timing-free ECDLP_RESULT_JSON.
"""
import json
import math
import random
import sys
import time

P = (1 << 256) - (1 << 32) - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE

SEED = 8916
NUM_SCALARS = 5000
NUM_EC_EVALS = 50


def ec_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (pow(x, 3, P) + 7)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_phi(pt):
    if pt is None:
        return None
    return ((BETA * pt[0]) % P, pt[1])


def jac_dbl(J):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (0, 1, 0)
    A = (X * X) % P
    B = (Y * Y) % P
    C = (B * B) % P
    D = (2 * ((X + B) * (X + B) - A - C)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_madd(J1, aff2):
    if aff2 is None:
        return J1
    X1, Y1, Z1 = J1
    x2, y2 = aff2
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 % P * Z1Z1) % P
    H = (U2 - X1) % P
    R = (2 * (S2 - Y1)) % P
    if H == 0:
        if R == 0:
            return jac_dbl(J1)
        return (0, 1, 0)
    HH = (H * H) % P
    I = (4 * HH) % P
    J = (H * I) % P
    V = (X1 * I) % P
    X3 = (R * R - J - 2 * V) % P
    Y3 = (R * (V - X3) - 2 * Y1 * J) % P
    Z3 = ((Z1 + H) * (Z1 + H) - Z1Z1 - HH) % P
    return (X3, Y3, Z3)


def jac_to_aff(J):
    X, Y, Z = J
    if Z % P == 0:
        return None
    zi = pow(Z, -1, P)
    z2 = (zi * zi) % P
    z3 = (z2 * zi) % P
    return ((X * z2) % P, (Y * z3) % P)


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    """Unreduced binary double-and-add scalar multiplication (never k %= n)."""
    if k < 0:
        pt = ec_neg(pt)
        k = -k
    if pt is None or k == 0:
        return None
    res = (0, 1, 0)
    for bit in range(k.bit_length() - 1, -1, -1):
        res = jac_dbl(res)
        if (k >> bit) & 1:
            res = jac_madd(res, pt)
    return jac_to_aff(res)


def half_eea_glv_basis(n: int, lam: int):
    """Derive short GLV lattice basis (v1, v2) for k1 + k2*lam == 0 (mod n)."""
    r0, r1 = n, lam
    t0, t1 = 0, 1
    bound = math.isqrt(n)
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    # Now r1 <= sqrt(n) < r0; next step gives (r2, t2)
    q = r0 // r1
    r2 = r0 - q * r1
    t2 = t0 - q * t1
    v1 = (r1, -t1)
    cand_a = (r0, -t0)
    cand_b = (r2, -t2)
    norm_a = cand_a[0] * cand_a[0] + cand_a[1] * cand_a[1]
    norm_b = cand_b[0] * cand_b[0] + cand_b[1] * cand_b[1]
    v2 = cand_a if norm_a <= norm_b else cand_b
    return v1, v2


def round_div(num: int, den: int) -> int:
    """Exact nearest-integer division (half-up) for den > 0."""
    if den < 0:
        num, den = -num, -den
    return (2 * num + den) // (2 * den)


def babai_glv_decompose(k: int, v1, v2):
    """Babai nearest-plane / coordinate rounding in GLV lattice spanned by (v1, v2)."""
    a1, b1 = v1
    a2, b2 = v2
    det = a1 * b2 - a2 * b1
    c1 = round_div(b2 * k, det)
    c2 = round_div(-b1 * k, det)
    k1 = k - c1 * a1 - c2 * a2
    k2 = -c1 * b1 - c2 * b2
    return k1, k2


def to_2naf(k: int):
    """Standard 2-NAF representation (LSB first) for integer k >= 0."""
    digits = []
    m = k
    while m > 0:
        if m & 1:
            d = 2 - (m & 3)
            m = (m - d) >> 1
        else:
            d = 0
            m >>= 1
        digits.append(d)
    return digits


def eval_signed_digits(digits) -> int:
    val = 0
    for d in reversed(digits):
        val = (val << 1) + d
    return val


def to_jsf(k0: int, k1: int):
    """Solinas (2001) Joint Sparse Form (LSB first) for non-negative pair (k0, k1)."""
    d0 = 0
    d1 = 0
    u0_list = []
    u1_list = []
    a0, a1 = k0, k1
    while a0 + d0 > 0 or a1 + d1 > 0:
        L0 = a0 + d0
        L1 = a1 + d1
        if (L0 & 1) == 0:
            u0 = 0
        else:
            u0 = 2 - (L0 & 3)
            if (L0 & 7) in (3, 5) and (L1 & 3) == 2:
                u0 = -u0
        if (L1 & 1) == 0:
            u1 = 0
        else:
            u1 = 2 - (L1 & 3)
            if (L1 & 7) in (3, 5) and (L0 & 3) == 2:
                u1 = -u1
        u0_list.append(u0)
        u1_list.append(u1)
        if 2 * d0 == 1 + u0:
            d0 = 1 - d0
        if 2 * d1 == 1 + u1:
            d1 = 1 - d1
        a0 >>= 1
        a1 >>= 1
    return u0_list, u1_list


def check_jsf_invariants(u0, u1) -> bool:
    """Verify all three Solinas JSF invariants on (u0, u1) (LSB first)."""
    L = len(u0)
    if L != len(u1):
        return False
    # JSF-1: of any 3 consecutive columns, at least one is (0, 0)
    for i in range(L - 2):
        if (
            (u0[i] != 0 or u1[i] != 0)
            and (u0[i + 1] != 0 or u1[i + 1] != 0)
            and (u0[i + 2] != 0 or u1[i + 2] != 0)
        ):
            return False
    # JSF-2 & JSF-3: adjacent nonzero digits in row r have same sign, and
    # in the other row the MSB-side digit (i+1) is nonzero while LSB-side (i) is 0
    for i in range(L - 1):
        if u0[i] != 0 and u0[i + 1] != 0:
            if u0[i] != u0[i + 1]:
                return False
            if not (u1[i + 1] != 0 and u1[i] == 0):
                return False
        if u1[i] != 0 and u1[i + 1] != 0:
            if u1[i] != u1[i + 1]:
                return False
            if not (u0[i + 1] != 0 and u0[i] == 0):
                return False
    return True


def ec_eval_2naf(digits, base):
    """Evaluate 2-NAF on secp256k1 in Jacobian coordinates; return (aff, dbls, adds)."""
    if not digits:
        return None, 0, 0
    neg_base = ec_neg(base)
    top = digits[-1]
    cur = base if top == 1 else neg_base
    J = (cur[0], cur[1], 1)
    dbls = 0
    adds = 0
    for d in reversed(digits[:-1]):
        J = jac_dbl(J)
        dbls += 1
        if d == 1:
            J = jac_madd(J, base)
            adds += 1
        elif d == -1:
            J = jac_madd(J, neg_base)
            adds += 1
    return jac_to_aff(J), dbls, adds


def ec_eval_glv_jsf(k1: int, k2: int, u0, u1, base):
    """Evaluate k1*base + k2*phi(base) via JSF of (|k1|, |k2|); return (aff, dbls, online_adds, precomp_adds)."""
    P1 = base if k1 >= 0 else ec_neg(base)
    P2_base = ec_phi(base)
    P2 = P2_base if k2 >= 0 else ec_neg(P2_base)
    P1_plus_P2 = aff_add(P1, P2)
    P1_minus_P2 = aff_add(P1, ec_neg(P2))
    precomp_adds = 2
    lookup = {
        (1, 0): P1,
        (-1, 0): ec_neg(P1),
        (0, 1): P2,
        (0, -1): ec_neg(P2),
        (1, 1): P1_plus_P2,
        (-1, -1): ec_neg(P1_plus_P2),
        (1, -1): P1_minus_P2,
        (-1, 1): ec_neg(P1_minus_P2),
    }
    L = len(u0)
    if L == 0:
        return None, 0, 0, precomp_adds
    top_pair = (u0[-1], u1[-1])
    init_pt = lookup[top_pair]
    J = (0, 1, 0) if init_pt is None else (init_pt[0], init_pt[1], 1)
    dbls = 0
    adds = 0
    for i in range(L - 2, -1, -1):
        J = jac_dbl(J)
        dbls += 1
        pair = (u0[i], u1[i])
        if pair != (0, 0):
            J = jac_madd(J, lookup[pair])
            adds += 1
    return jac_to_aff(J), dbls, adds, precomp_adds


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Certify secp256k1 curve, unreduced order n, endomorphism phi(G) = [lam]G, and GLV basis
    g_on_curve = ec_on_curve(G)
    lam_eq_ok = (LAM * LAM + LAM + 1) % N == 0
    beta_eq_ok = (BETA * BETA + BETA + 1) % P == 0
    unreduced_nG_O = ec_mul_unreduced(N, G) is None
    unreduced_nm1G_negG = ec_mul_unreduced(N - 1, G) == ec_neg(G)
    phi_eq_lamG = ec_phi(G) == ec_mul_unreduced(LAM, G)

    v1, v2 = half_eea_glv_basis(N, LAM)
    det = v1[0] * v2[1] - v2[0] * v1[1]
    basis_ok = (
        abs(det) == N
        and (v1[0] + v1[1] * LAM) % N == 0
        and (v2[0] + v2[1] * LAM) % N == 0
    )
    cert_ok = (
        g_on_curve
        and lam_eq_ok
        and beta_eq_ok
        and unreduced_nG_O
        and unreduced_nm1G_negG
        and phi_eq_lamG
        and basis_ok
    )
    if not cert_ok:
        violations += 1

    # 2. Recode 5,000 uniform random scalars k in [1, n - 1]
    rng = random.Random(SEED)
    naf_recon_ok = 0
    naf_inv_ok = 0
    glv_cong_ok = 0
    jsf_recon_ok = 0
    jsf_inv_ok = 0

    naf_dbls_sum = 0
    naf_hw_sum = 0
    naf_online_adds_sum = 0

    jsf_dbls_sum = 0
    jsf_jhw_sum = 0
    jsf_online_adds_sum = 0
    jsf_max_len = 0
    jsf_max_jhw = 0
    glv_max_abs_bits = 0

    ec_evals_checked = 0
    ec_2naf_matches = 0
    ec_glv_jsf_matches = 0
    ec_op_count_matches = 0

    for idx in range(NUM_SCALARS):
        k = rng.randrange(1, N)

        # 2-NAF
        naf = to_2naf(k)
        if eval_signed_digits(naf) == k:
            naf_recon_ok += 1
        else:
            violations += 1
        if all(naf[i] * naf[i + 1] == 0 for i in range(len(naf) - 1)):
            naf_inv_ok += 1
        else:
            violations += 1
        n_dbl = max(0, len(naf) - 1)
        n_hw = sum(1 for d in naf if d != 0)
        n_oadd = max(0, n_hw - 1)
        naf_dbls_sum += n_dbl
        naf_hw_sum += n_hw
        naf_online_adds_sum += n_oadd

        # Babai GLV + JSF
        k1, k2 = babai_glv_decompose(k, v1, v2)
        if (k1 + k2 * LAM) % N == k % N:
            glv_cong_ok += 1
        else:
            violations += 1
        ak1, ak2 = abs(k1), abs(k2)
        glv_max_abs_bits = max(glv_max_abs_bits, ak1.bit_length(), ak2.bit_length())

        u0, u1 = to_jsf(ak1, ak2)
        if eval_signed_digits(u0) == ak1 and eval_signed_digits(u1) == ak2:
            jsf_recon_ok += 1
        else:
            violations += 1
        if check_jsf_invariants(u0, u1):
            jsf_inv_ok += 1
        else:
            violations += 1

        j_len = len(u0)
        j_dbl = max(0, j_len - 1)
        j_jhw = sum(1 for a, b in zip(u0, u1) if a != 0 or b != 0)
        j_oadd = max(0, j_jhw - 1)
        jsf_dbls_sum += j_dbl
        jsf_jhw_sum += j_jhw
        jsf_online_adds_sum += j_oadd
        jsf_max_len = max(jsf_max_len, j_len)
        jsf_max_jhw = max(jsf_max_jhw, j_jhw)

        # Full secp256k1 curve evaluation on the first 50 scalars
        if idx < NUM_EC_EVALS:
            ec_evals_checked += 1
            ref_pt = ec_mul_unreduced(k, G)
            pt_naf, live_ndbl, live_nadd = ec_eval_2naf(naf, G)
            pt_jsf, live_jdbl, live_jadd, live_pre = ec_eval_glv_jsf(k1, k2, u0, u1, G)
            if pt_naf == ref_pt:
                ec_2naf_matches += 1
            else:
                violations += 1
            if pt_jsf == ref_pt:
                ec_glv_jsf_matches += 1
            else:
                violations += 1
            if (
                live_ndbl == n_dbl
                and live_nadd == n_oadd
                and live_jdbl == j_dbl
                and live_jadd == j_oadd
                and live_pre == 2
            ):
                ec_op_count_matches += 1
            else:
                violations += 1

    # Summary statistics (both online-only and including 2 precomp adds P1+P2, P1-P2)
    naf_mean_dbls = naf_dbls_sum / NUM_SCALARS
    naf_mean_hw = naf_hw_sum / NUM_SCALARS
    naf_mean_online_adds = naf_online_adds_sum / NUM_SCALARS
    naf_mean_total_online = naf_mean_dbls + naf_mean_online_adds
    naf_mean_total_hw = naf_mean_dbls + naf_mean_hw

    jsf_mean_dbls = jsf_dbls_sum / NUM_SCALARS
    jsf_mean_jhw = jsf_jhw_sum / NUM_SCALARS
    jsf_mean_online_adds = jsf_online_adds_sum / NUM_SCALARS
    jsf_mean_total_online = jsf_mean_dbls + jsf_mean_online_adds
    jsf_mean_total_with_precomp = jsf_mean_dbls + jsf_mean_online_adds + 2.0
    jsf_mean_total_jhw_with_precomp = jsf_mean_dbls + jsf_mean_jhw + 2.0

    pct_red_online = 100.0 * (naf_mean_total_online - jsf_mean_total_online) / naf_mean_total_online
    pct_red_with_precomp = (
        100.0 * (naf_mean_total_online - jsf_mean_total_with_precomp) / naf_mean_total_online
    )
    pct_red_jhw_with_precomp = (
        100.0 * (naf_mean_total_hw - jsf_mean_total_jhw_with_precomp) / naf_mean_total_hw
    )

    jhw_le_66_ok = jsf_mean_jhw <= 66.0
    dbls_le_129_ok = jsf_mean_dbls <= 129.0
    red_gt_40_online_ok = pct_red_online > 40.0
    red_gt_40_with_precomp_ok = pct_red_with_precomp > 40.0
    recon_100pct_ok = (
        naf_recon_ok == NUM_SCALARS
        and naf_inv_ok == NUM_SCALARS
        and glv_cong_ok == NUM_SCALARS
        and jsf_recon_ok == NUM_SCALARS
        and jsf_inv_ok == NUM_SCALARS
    )
    ec_50_ok = (
        ec_evals_checked == NUM_EC_EVALS
        and ec_2naf_matches == NUM_EC_EVALS
        and ec_glv_jsf_matches == NUM_EC_EVALS
        and ec_op_count_matches == NUM_EC_EVALS
    )
    hypothesis_holds = (
        cert_ok
        and recon_100pct_ok
        and ec_50_ok
        and jhw_le_66_ok
        and dbls_le_129_ok
        and red_gt_40_online_ok
        and red_gt_40_with_precomp_ok
        and violations == 0
    )

    elapsed = time.perf_counter() - t0
    print(
        "| Method | Mean Doublings | Mean Weight (HW/JHW) | Mean Online Adds | "
        "Precomp Adds | Total Ops (Online) | Total Ops (incl. Precomp) | Reduction vs 2-NAF |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| 256-bit 2-NAF | {naf_mean_dbls:.4f} | {naf_mean_hw:.4f} | "
        f"{naf_mean_online_adds:.4f} | 0 | {naf_mean_total_online:.4f} | "
        f"{naf_mean_total_online:.4f} | - |",
        file=sys.stderr,
    )
    print(
        f"| GLV + JSF | {jsf_mean_dbls:.4f} | {jsf_mean_jhw:.4f} | "
        f"{jsf_mean_online_adds:.4f} | 2 | {jsf_mean_total_online:.4f} | "
        f"{jsf_mean_total_with_precomp:.4f} | {pct_red_with_precomp:.4f}% (online {pct_red_online:.4f}%) |",
        file=sys.stderr,
    )
    print(
        f"Completed T-8916 in {elapsed:.3f}s; 5000/5000 recon/invariants={recon_100pct_ok}, "
        f"50/50 EC={ec_50_ok}, verdict={'verified' if hypothesis_holds else 'falsified'}, "
        f"violations={violations}",
        file=sys.stderr,
    )

    out = {
        "task": "T-8916",
        "seed": SEED,
        "num_scalars": NUM_SCALARS,
        "num_ec_evals": NUM_EC_EVALS,
        "cert_ok": cert_ok,
        "glv_v1_0_hex": hex(v1[0]),
        "glv_v1_1_hex": hex(v1[1]),
        "glv_v2_0_hex": hex(v2[0]),
        "glv_v2_1_hex": hex(v2[1]),
        "glv_max_abs_bits": glv_max_abs_bits,
        "naf_recon_ok": naf_recon_ok,
        "naf_inv_ok": naf_inv_ok,
        "glv_cong_ok": glv_cong_ok,
        "jsf_recon_ok": jsf_recon_ok,
        "jsf_inv_ok": jsf_inv_ok,
        "recon_100pct_ok": recon_100pct_ok,
        "ec_evals_checked": ec_evals_checked,
        "ec_2naf_matches": ec_2naf_matches,
        "ec_glv_jsf_matches": ec_glv_jsf_matches,
        "ec_op_count_matches": ec_op_count_matches,
        "ec_50_ok": ec_50_ok,
        "naf_mean_doublings": round(naf_mean_dbls, 4),
        "naf_mean_hw": round(naf_mean_hw, 4),
        "naf_mean_online_adds": round(naf_mean_online_adds, 4),
        "naf_mean_total_online_ops": round(naf_mean_total_online, 4),
        "naf_mean_total_hw_ops": round(naf_mean_total_hw, 4),
        "jsf_mean_doublings": round(jsf_mean_dbls, 4),
        "jsf_mean_jhw": round(jsf_mean_jhw, 4),
        "jsf_mean_online_adds": round(jsf_mean_online_adds, 4),
        "jsf_precomp_adds": 2,
        "jsf_mean_total_online_ops": round(jsf_mean_total_online, 4),
        "jsf_mean_total_with_precomp_ops": round(jsf_mean_total_with_precomp, 4),
        "jsf_max_len": jsf_max_len,
        "jsf_max_jhw": jsf_max_jhw,
        "pct_reduction_online": round(pct_red_online, 4),
        "pct_reduction_with_precomp": round(pct_red_with_precomp, 4),
        "pct_reduction_jhw_with_precomp": round(pct_red_jhw_with_precomp, 4),
        "jhw_le_66_ok": jhw_le_66_ok,
        "dbls_le_129_ok": dbls_le_129_ok,
        "red_gt_40_online_ok": red_gt_40_online_ok,
        "red_gt_40_with_precomp_ok": red_gt_40_with_precomp_ok,
        "no_ecdlp_security_claim": True,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": hypothesis_holds,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8946:
Curve25519 cofactor-8 small-subgroup confinement and exact RFC 7748 x-ladder
low-order annihilation.

Implements the exact RFC 7748 Curve25519 Montgomery x-only ladder (xDBL + xADD)
over F_p (p = 2^255 - 19, A = 486662, a24 = 121665, #E(F_p) = 8r) with NO
scalar reduction modulo r:
  1. Certifies the ladder against RFC 7748 Section 5.2 test vectors 1 & 2,
     basepoint u = 9 unreduced order ([r]9 -> Z = 0, [r-1]9 -> x = 9), and
     a full-order point P_full = G + P_8 ([r]P_full = P_8, [4r]P_full = (0,0),
     [8r]P_full = O).
  2. Algebraically derives all rational order-2, 4, 8 x-coordinates:
     - order 2: x = 0 (unique rational 2-torsion; A^2 - 4 is QNR mod p)
     - order 4: x = 1 on E (A + 2 is QR) and x = p - 1 on twist E^t (A - 2 QNR)
     - order 8: x_8, x_8^{-1} on E solving (u - 2)^2 = 4(A + 2), u = x + 1/x
       (no rational order-8 points on E^t since 2 - A is QNR),
     and certifies exact affine Montgomery group-law orders on E and E^t.
  3. Tests 50 seeded RFC 7748 clamped scalars (k == 0 mod 8, 2^254 <= k < 2^255)
     across all 5 low-order x-coordinates (250 runs), confirming 100% (50/50
     each) annihilation to Z = 0 (affine output 0) while basepoint u = 9 stays
     nontrivial (50/50).
  4. Tests 50 seeded unclamped 255-bit scalars (covering all 8 residues mod 8)
     on both order-8 points x_8, x_8^{-1} (plus order-4 points 1, p - 1):
     - In projective Kummer coordinates (X_2 : Z_2) in P^1(F_p), the single
       order-8 point yields 5 distinct outputs (0 degeneracies) classifying
       +/-k mod 8 in {0, +/-1, +/-2, +/-3, 4} with 50/50 (100%) accuracy.
     - Explicitly documents the RFC 7748 affine serialization nuance:
       x_aff = X_2 * Z_2^(p-2) mod p maps both INF (k == 0 mod 8, Z_2 = 0)
       and (0,0) (k == 4 mod 8, X_2 = 0, Z_2 != 0) to 0 (4 affine outputs),
       and verifies that comparing x([k](G + P_8)) against x([k]G) separates
       k == 0 from k == 4 (mod 8) even under affine-only RFC 7748 output.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON to stdout; summary
table and wall-clock timings go to stderr only.
"""
import json
import random
import sys
import time

SEED = 8946
P = (1 << 255) - 19
A = 486662
A24 = (A - 2) // 4  # 121665
R = (1 << 252) + 27742317777372353535851937790883648493
TWIST_D = 2  # QNR mod P (since P == 5 mod 8)

# RFC 7748 Section 5.2 official test vectors (hex, little-endian)
TV1_K = "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4"
TV1_U = "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c"
TV1_OUT = "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552"

TV2_K = "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d"
TV2_U = "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493"
TV2_OUT = "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957"


def legendre(a):
    """Return Legendre symbol (a / P) in {0, 1, -1}."""
    a %= P
    if a == 0:
        return 0
    v = pow(a, (P - 1) // 2, P)
    return 1 if v == 1 else -1


def sqrt_mod_p(a):
    """Deterministic square root mod P = 2^255 - 19 (P == 5 mod 8)."""
    a %= P
    if a == 0:
        return 0
    if legendre(a) != 1:
        return None
    x = pow(a, (P + 3) // 8, P)
    if (x * x) % P != a:
        x = (x * pow(2, (P - 1) // 4, P)) % P
    if (x * x) % P != a:
        return None
    return min(x, P - x)


def clamp_scalar_bytes(raw32):
    """Exact RFC 7748 Section 5 scalar clamping on 32 little-endian bytes."""
    b = bytearray(raw32)
    b[0] &= 248
    b[31] &= 127
    b[31] |= 64
    return int.from_bytes(b, "little")


def decode_u_rfc7748(raw32):
    """Exact RFC 7748 Section 5 u-coordinate decoding (clears MSB bit 255)."""
    b = bytearray(raw32)
    b[31] &= 127
    return int.from_bytes(b, "little") % P


def rfc7748_ladder(k, u):
    """Exact RFC 7748 Section 5 Montgomery x-only ladder (unreduced scalar k).

    Returns (x_aff, X_2, Z_2) where x_aff = X_2 * Z_2^(P-2) mod P.
    Loops over bits t = max(254, k.bit_length()-1) down to 0 so unreduced
    scalars > 2^255 (like 8*r) work identically without modular reduction,
    and all 255-bit RFC 7748 scalars execute the exact 255-step loop 254..0.
    """
    x_1 = u % P
    x_2, z_2 = 1, 0
    x_3, z_3 = x_1, 1
    swap = 0
    top_bit = max(254, k.bit_length() - 1)
    for t in range(top_bit, -1, -1):
        k_t = (k >> t) & 1
        swap ^= k_t
        if swap:
            x_2, x_3 = x_3, x_2
            z_2, z_3 = z_3, z_2
        swap = k_t

        a_ = (x_2 + z_2) % P
        aa = (a_ * a_) % P
        b_ = (x_2 - z_2) % P
        bb = (b_ * b_) % P
        e_ = (aa - bb) % P
        c_ = (x_3 + z_3) % P
        d_ = (x_3 - z_3) % P
        da = (d_ * a_) % P
        cb = (c_ * b_) % P
        x_3 = pow(da + cb, 2, P)
        z_3 = (x_1 * pow(da - cb, 2, P)) % P
        x_2 = (aa * bb) % P
        z_2 = (e_ * (aa + A24 * e_)) % P

    if swap:
        x_2, x_3 = x_3, x_2
        z_2, z_3 = z_3, z_2
    x_aff = (x_2 * pow(z_2, P - 2, P)) % P
    return x_aff, x_2, z_2


# Exact affine Montgomery group law on B * y^2 = x^3 + A * x^2 + x
def mont_on_curve(pt, B=1):
    if pt is None:
        return True
    x, y = pt
    return (B * y * y - (pow(x, 3, P) + A * x * x + x)) % P == 0


def mont_add(p1, p2, B=1):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        num = (3 * x1 * x1 + 2 * A * x1 + 1) % P
        den = (2 * B * y1) % P
        lam = (num * pow(den, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (B * lam * lam - A - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def mont_mul(k, pt, B=1):
    """Unreduced binary double-and-add on B*y^2 = x^3 + A*x^2 + x."""
    res = None
    acc = pt
    m = k
    while m > 0:
        if m & 1:
            res = mont_add(res, acc, B=B)
        acc = mont_add(acc, acc, B=B)
        m >>= 1
    return res


def derive_low_order_x():
    """Algebraically derive rational order-2, 4, 8 x-coordinates on E and E^t."""
    # Order 2: x = 0; check x^2 + A*x + 1 has no F_p roots (A^2 - 4 is QNR).
    a2_m4_qnr = (legendre(A * A - 4) == -1)

    # Order 4: x([2]P) = 0 <=> (x^2 - 1)^2 = 0 <=> x in {1, P - 1}.
    x4_e = 1
    x4_t = P - 1
    x4_e_on_e = (legendre(A + 2) == 1)
    x4_t_on_twist = (legendre(A - 2) == -1)

    # Order 8 on E: x([2]P) = 1 <=> (x^2 - 1)^2 = 4x(x^2 + Ax + 1)
    # <=> u = x + 1/x satisfies (u - 2)^2 = 4(A + 2).
    s = sqrt_mod_p(A + 2)
    ord8_xs = []
    if s is not None:
        inv2 = (P + 1) // 2
        for sign in (1, -1):
            u = (2 + 2 * sign * s) % P
            sd = sqrt_mod_p(u * u - 4)
            if sd is not None:
                x1 = ((u + sd) * inv2) % P
                x2 = ((u - sd) * inv2) % P
                ord8_xs.extend([x1, x2])
    ord8_xs = sorted(set(ord8_xs))

    # Order 8 on twist E^t: x([2]P) = -1 <=> (u + 2)^2 = 4(2 - A); check QNR.
    twist_no_ord8 = (legendre(2 - A) == -1)
    return a2_m4_qnr, x4_e, x4_e_on_e, x4_t, x4_t_on_twist, ord8_xs, twist_no_ord8


def classify_kummer_ord8(x_aff, x_2, z_2, x8_a, x8_b):
    """Classify projective Kummer output (X_2 : Z_2) in P^1(F_p) on P_8."""
    if x_2 == 0 and z_2 == 0:
        return "DEGEN"
    if z_2 == 0:
        return "0"        # INF = O (k == 0 mod 8)
    if x_2 == 0:
        return "4"        # (0, 0) (k == 4 mod 8)
    if x_aff == x8_a:
        return "pm1"      # +/-P_8 (k == +/-1 mod 8)
    if x_aff == 1:
        return "pm2"      # +/-P_4 (k == +/-2 mod 8)
    if x_aff == x8_b:
        return "pm3"      # +/-3P_8 (k == +/-3 mod 8)
    return "OTHER"


def expected_pm_mod8(k):
    m = k % 8
    d = min(m, 8 - m)
    if d == 0:
        return "0"
    if d == 4:
        return "4"
    return f"pm{d}"


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    # 1. Certify RFC 7748 official test vectors 1 & 2
    tv1_k = clamp_scalar_bytes(bytes.fromhex(TV1_K))
    tv1_u = decode_u_rfc7748(bytes.fromhex(TV1_U))
    tv1_got = rfc7748_ladder(tv1_k, tv1_u)[0].to_bytes(32, "little").hex()
    tv1_ok = (tv1_got == TV1_OUT)

    tv2_k = clamp_scalar_bytes(bytes.fromhex(TV2_K))
    tv2_u = decode_u_rfc7748(bytes.fromhex(TV2_U))
    tv2_got = rfc7748_ladder(tv2_k, tv2_u)[0].to_bytes(32, "little").hex()
    tv2_ok = (tv2_got == TV2_OUT)
    if not (tv1_ok and tv2_ok):
        violations += 1

    # 2. Certify Curve25519 basepoint u = 9 (unreduced [r]G = O, [r-1]G = -G)
    y9 = sqrt_mod_p(pow(9, 3, P) + A * 81 + 9)
    G = (9, y9) if y9 is not None else None
    g_on_curve = (G is not None and mont_on_curve(G, B=1))
    _, r9_x2, r9_z2 = rfc7748_ladder(R, 9)
    rm1_aff, _, rm1_z2 = rfc7748_ladder(R - 1, 9)
    basepoint_order_r_ok = (g_on_curve and r9_z2 == 0 and rm1_z2 != 0 and rm1_aff == 9)
    if not basepoint_order_r_ok:
        violations += 1

    # 3. Algebraically derive low-order x-coordinates and certify exact orders
    (a2_m4_qnr, x4_e, x4_e_on_e, x4_t, x4_t_on_twist,
     ord8_xs, twist_no_ord8) = derive_low_order_x()
    if not (a2_m4_qnr and x4_e_on_e and x4_t_on_twist and len(ord8_xs) == 2 and twist_no_ord8):
        violations += 1
    x8_a, x8_b = ord8_xs[0], ord8_xs[1]
    ord8_reciprocal_ok = ((x8_a * x8_b) % P == 1)
    if not ord8_reciprocal_ok:
        violations += 1

    # Explicit affine points and exact group-law order verification on E and E^t
    P2 = (0, 0)
    P4 = (1, sqrt_mod_p(A + 2))
    P8_a = (x8_a, sqrt_mod_p(pow(x8_a, 3, P) + A * x8_a * x8_a + x8_a))
    P8_b = (x8_b, sqrt_mod_p(pow(x8_b, 3, P) + A * x8_b * x8_b + x8_b))
    # Twist order-4 point on TWIST_D * y^2 = x^3 + A*x^2 + x at x = P - 1
    rhs_m1 = (pow(x4_t, 3, P) + A * x4_t * x4_t + x4_t) % P  # A - 2 (QNR)
    y4_t = sqrt_mod_p(rhs_m1 * pow(TWIST_D, -1, P))
    P4_t = (x4_t, y4_t)

    affine_orders_ok = (
        mont_on_curve(P2, 1) and mont_mul(2, P2, 1) is None
        and mont_on_curve(P4, 1) and mont_mul(2, P4, 1) == P2 and mont_mul(4, P4, 1) is None
        and mont_on_curve(P8_a, 1) and mont_mul(2, P8_a, 1)[0] == 1
        and mont_mul(3, P8_a, 1)[0] == x8_b and mont_mul(4, P8_a, 1) == P2
        and mont_mul(8, P8_a, 1) is None
        and mont_on_curve(P8_b, 1) and mont_mul(2, P8_b, 1)[0] == 1
        and mont_mul(3, P8_b, 1)[0] == x8_a and mont_mul(4, P8_b, 1) == P2
        and mont_mul(8, P8_b, 1) is None
        and mont_on_curve(P4_t, TWIST_D)
        and mont_mul(2, P4_t, TWIST_D) == P2
        and mont_mul(4, P4_t, TWIST_D) is None
    )
    if not affine_orders_ok:
        violations += 1

    # Full-order point P_full = G + P8_a: unreduced [r]P_full has x = x8_a,
    # [4r]P_full = (0,0), [8r]P_full = O (certifies #E(F_p) = 8r)
    P_full = mont_add(G, P8_a, B=1)
    r_full_aff, _, r_full_z2 = rfc7748_ladder(R, P_full[0])
    r4_full_aff, r4_full_x2, r4_full_z2 = rfc7748_ladder(4 * R, P_full[0])
    _, _, r8_full_z2 = rfc7748_ladder(8 * R, P_full[0])
    # Note: R == 5 mod 8 -> [R]P8_a = [5]P8_a = -3*P8_a which has x = x8_b!
    r_mod8 = R % 8
    expected_r_full_x = x8_a if r_mod8 in (1, 7) else x8_b
    full_order_8r_ok = (
        mont_on_curve(P_full, 1)
        and r_full_z2 != 0 and r_full_aff == expected_r_full_x
        and r4_full_z2 != 0 and r4_full_x2 == 0 and r4_full_aff == 0
        and r8_full_z2 == 0
    )
    if not full_order_8r_ok:
        violations += 1

    low_order_points = [
        ("ord2_x0", 0, 2, "E & E^t"),
        ("ord4_x1", x4_e, 4, "E"),
        ("ord4_xm1", x4_t, 4, "E^t"),
        ("ord8_x8a", x8_a, 8, "E"),
        ("ord8_x8b", x8_b, 8, "E"),
    ]

    # 4. Experiment (a): 50 seeded RFC 7748 clamped scalars across all 5 low-order points
    n_clamped = 50
    clamped_scalars = []
    for _ in range(n_clamped):
        raw = bytes(rng.getrandbits(8) for _ in range(32))
        k_c = clamp_scalar_bytes(raw)
        if (k_c % 8 != 0) or not ((1 << 254) <= k_c < (1 << 255)):
            violations += 1
        clamped_scalars.append(k_c)

    clamped_annih_counts = {}
    clamped_total_annih = 0
    for label, xv, _, _ in low_order_points:
        cnt = 0
        for k_c in clamped_scalars:
            xa, _, z2 = rfc7748_ladder(k_c, xv)
            if z2 == 0 and xa == 0:
                cnt += 1
            else:
                violations += 1
        clamped_annih_counts[label] = cnt
        clamped_total_annih += cnt

    # Sanity check: clamped scalars on basepoint u = 9 stay nontrivial
    clamped_basepoint_nontrivial = 0
    for k_c in clamped_scalars:
        xa, _, z2 = rfc7748_ladder(k_c, 9)
        if z2 != 0 and xa != 0:
            clamped_basepoint_nontrivial += 1
        else:
            violations += 1

    # 5. Experiment (b): 50 seeded unclamped 255-bit scalars (all 8 residues mod 8)
    n_unclamped = 50
    unclamped_scalars = []
    for i in range(n_unclamped):
        hi = rng.getrandbits(252)
        if i < 8:
            k_u = (hi << 3) | i  # guarantees every residue 0..7 mod 8 appears
        else:
            k_u = (hi << 3) | rng.getrandbits(3)
        unclamped_scalars.append(k_u)

    # Classify +/-k mod 8 on x8_a (primary) and x8_b (complementary cross-check)
    proj_correct_a = 0
    proj_correct_b = 0
    degen_ord8 = 0
    proj_outputs_a = set()
    aff_outputs_a = set()
    class_counts_a = {"0": 0, "pm1": 0, "pm2": 0, "pm3": 0, "4": 0}
    aff_zero_from_mod8_0 = 0
    aff_zero_from_mod8_4 = 0
    hybrid_0_vs_4_separated = 0
    hybrid_0_vs_4_total = 0

    for k_u in unclamped_scalars:
        truth = expected_pm_mod8(k_u)
        class_counts_a[truth] += 1

        xa, x2a, z2a = rfc7748_ladder(k_u, x8_a)
        cls_a = classify_kummer_ord8(xa, x2a, z2a, x8_a, x8_b)
        if cls_a == "DEGEN":
            degen_ord8 += 1
            violations += 1
        proj_outputs_a.add(cls_a)
        aff_outputs_a.add(xa)
        if cls_a == truth:
            proj_correct_a += 1
        else:
            violations += 1

        # Track RFC 7748 affine 0 collision between k==0 and k==4 (mod 8)
        if k_u % 8 == 0 and xa == 0:
            aff_zero_from_mod8_0 += 1
        if k_u % 8 == 4 and xa == 0:
            aff_zero_from_mod8_4 += 1

        # Active hybrid separation of k==0 vs k==4 (mod 8) via affine-only oracle
        # on G and G + P_8: for k==0 mod 8, x([k](G+P_8)) == x([k]G);
        # for k==4 mod 8, [k](G+P_8) = [k]G + (0,0) => x = 1/x([k]G).
        if k_u % 4 == 0:
            hybrid_0_vs_4_total += 1
            xg_k, _, zg_k = rfc7748_ladder(k_u, 9)
            xf_k, _, zf_k = rfc7748_ladder(k_u, P_full[0])
            if zg_k != 0 and zf_k != 0:
                if k_u % 8 == 0 and xf_k == xg_k:
                    hybrid_0_vs_4_separated += 1
                elif k_u % 8 == 4 and (xf_k * xg_k) % P == 1:
                    hybrid_0_vs_4_separated += 1
                else:
                    violations += 1

        # Complementary cross-check on x8_b = 1/x8_a (swaps pm1 <-> pm3, identical 5-way)
        xb, x2b, z2b = rfc7748_ladder(k_u, x8_b)
        cls_b = classify_kummer_ord8(xb, x2b, z2b, x8_b, x8_a)
        if cls_b == "DEGEN":
            degen_ord8 += 1
            violations += 1
        if cls_b == truth:
            proj_correct_b += 1
        else:
            violations += 1

    # Also verify order-4 points x = 1 (on E) and x = p - 1 (on E^t) classify +/-k mod 4
    ord4_e_correct = 0
    ord4_t_correct = 0
    for k_u in unclamped_scalars:
        m4 = k_u % 4
        x1_a, x1_2, z1_2 = rfc7748_ladder(k_u, x4_e)
        ok_e = (
            (m4 == 0 and z1_2 == 0)
            or (m4 in (1, 3) and z1_2 != 0 and x1_a == 1)
            or (m4 == 2 and z1_2 != 0 and x1_2 == 0)
        )
        if ok_e:
            ord4_e_correct += 1
        else:
            violations += 1

        xm_a, xm_2, zm_2 = rfc7748_ladder(k_u, x4_t)
        ok_t = (
            (m4 == 0 and zm_2 == 0)
            or (m4 in (1, 3) and zm_2 != 0 and xm_a == x4_t)
            or (m4 == 2 and zm_2 != 0 and xm_2 == 0)
        )
        if ok_t:
            ord4_t_correct += 1
        else:
            violations += 1

    supported = (
        violations == 0
        and tv1_ok and tv2_ok
        and basepoint_order_r_ok
        and affine_orders_ok
        and full_order_8r_ok
        and clamped_total_annih == n_clamped * len(low_order_points)
        and clamped_basepoint_nontrivial == n_clamped
        and proj_correct_a == n_unclamped
        and proj_correct_b == n_unclamped
        and len(proj_outputs_a) == 5
        and len(aff_outputs_a) == 4
        and degen_ord8 == 0
        and ord4_e_correct == n_unclamped
        and ord4_t_correct == n_unclamped
        and hybrid_0_vs_4_separated == hybrid_0_vs_4_total
    )

    out = {
        "task": "T-8946",
        "seed": SEED,
        "rfc7748_tv1_ok": tv1_ok,
        "rfc7748_tv2_ok": tv2_ok,
        "basepoint_order_r_ok": basepoint_order_r_ok,
        "full_order_8r_ok": full_order_8r_ok,
        "a2_minus_4_qnr": a2_m4_qnr,
        "x4_e_on_curve": x4_e_on_e,
        "x4_twist_on_twist": x4_t_on_twist,
        "twist_no_ord8": twist_no_ord8,
        "ord8_count": len(ord8_xs),
        "ord8_reciprocal_ok": ord8_reciprocal_ok,
        "ord8_x_a_hex": hex(x8_a),
        "ord8_x_b_hex": hex(x8_b),
        "affine_orders_ok": affine_orders_ok,
        "clamped_trials": n_clamped,
        "clamped_ord2_x0_annih": clamped_annih_counts["ord2_x0"],
        "clamped_ord4_x1_annih": clamped_annih_counts["ord4_x1"],
        "clamped_ord4_xm1_annih": clamped_annih_counts["ord4_xm1"],
        "clamped_ord8_x8a_annih": clamped_annih_counts["ord8_x8a"],
        "clamped_ord8_x8b_annih": clamped_annih_counts["ord8_x8b"],
        "clamped_total_annih": clamped_total_annih,
        "clamped_total_runs": n_clamped * len(low_order_points),
        "clamped_basepoint_nontrivial": clamped_basepoint_nontrivial,
        "unclamped_trials": n_unclamped,
        "unclamped_class_0_cnt": class_counts_a["0"],
        "unclamped_class_pm1_cnt": class_counts_a["pm1"],
        "unclamped_class_pm2_cnt": class_counts_a["pm2"],
        "unclamped_class_pm3_cnt": class_counts_a["pm3"],
        "unclamped_class_4_cnt": class_counts_a["4"],
        "unclamped_ord8a_proj_distinct": len(proj_outputs_a),
        "unclamped_ord8a_proj_correct": proj_correct_a,
        "unclamped_ord8b_proj_correct": proj_correct_b,
        "unclamped_ord8_degen_count": degen_ord8,
        "unclamped_ord8a_affine_distinct": len(aff_outputs_a),
        "affine_zero_from_mod8_0": aff_zero_from_mod8_0,
        "affine_zero_from_mod8_4": aff_zero_from_mod8_4,
        "hybrid_0_vs_4_total": hybrid_0_vs_4_total,
        "hybrid_0_vs_4_separated": hybrid_0_vs_4_separated,
        "unclamped_ord4_e_correct": ord4_e_correct,
        "unclamped_ord4_t_correct": ord4_t_correct,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print("=== T-8946 Curve25519 Low-Order Annihilation & +/-k mod 8 Table ===", file=sys.stderr)
    print("| Low-order point | Order | Curve | Clamped Z=0 (x=0) | Unclamped proj accuracy |", file=sys.stderr)
    print("|---|---:|---|---:|---:|", file=sys.stderr)
    print(f"| x = 0 | 2 | E & E^t | {clamped_annih_counts['ord2_x0']}/{n_clamped} | n/a (x1=0 -> Z=0) |", file=sys.stderr)
    print(f"| x = 1 | 4 | E | {clamped_annih_counts['ord4_x1']}/{n_clamped} | {ord4_e_correct}/{n_unclamped} (+/-k mod 4, 3-way) |", file=sys.stderr)
    print(f"| x = p - 1 | 4 | E^t | {clamped_annih_counts['ord4_xm1']}/{n_clamped} | {ord4_t_correct}/{n_unclamped} (+/-k mod 4, 3-way) |", file=sys.stderr)
    print(f"| x = x8_a | 8 | E | {clamped_annih_counts['ord8_x8a']}/{n_clamped} | {proj_correct_a}/{n_unclamped} (+/-k mod 8, 5-way) |", file=sys.stderr)
    print(f"| x = x8_b = 1/x8_a | 8 | E | {clamped_annih_counts['ord8_x8b']}/{n_clamped} | {proj_correct_b}/{n_unclamped} (+/-k mod 8, 5-way) |", file=sys.stderr)
    print("", file=sys.stderr)
    print("| +/-k mod 8 class | Count (N=50) | Projective (X_2 : Z_2) | RFC 7748 affine X_2*Z_2^(p-2) |", file=sys.stderr)
    print("|---|---:|---|---|", file=sys.stderr)
    print(f"| 0 (k == 0 mod 8) | {class_counts_a['0']} | (X_2 != 0 : 0) = INF | 0 (collides with k == 4) |", file=sys.stderr)
    print(f"| +/-1 (1, 7 mod 8) | {class_counts_a['pm1']} | (x8_a : 1) | x8_a |", file=sys.stderr)
    print(f"| +/-2 (2, 6 mod 8) | {class_counts_a['pm2']} | (1 : 1) | 1 |", file=sys.stderr)
    print(f"| +/-3 (3, 5 mod 8) | {class_counts_a['pm3']} | (x8_b : 1) | x8_b |", file=sys.stderr)
    print(f"| 4 (k == 4 mod 8) | {class_counts_a['4']} | (0 : Z_2 != 0) = (0,0) | 0 (collides with k == 0) |", file=sys.stderr)
    print(
        f"Elapsed: {elapsed:.4f}s | clamped={clamped_total_annih}/250 | "
        f"proj_5way={proj_correct_a}/{n_unclamped} (distinct={len(proj_outputs_a)}) | "
        f"aff_distinct={len(aff_outputs_a)} | hybrid_0v4={hybrid_0_vs_4_separated}/{hybrid_0_vs_4_total} | "
        f"verdict={out['hypothesis_verdict']} | violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

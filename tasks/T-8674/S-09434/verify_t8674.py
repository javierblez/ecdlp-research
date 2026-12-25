#!/usr/bin/env python3
r"""Deterministic pure-stdlib verifier for T-8674:
Tests Ristretto255 (RFC 9496) on exact certified Ed25519 (-x^2 + y^2 = 1 + d*x^2*y^2
over p = 2^255 - 19, order 8*L, basepoint B).
Explicitly enumerates all 8 points of E[8] = <T_8> (certifying [8]T = O and exact
orders {1, 8, 4, 8, 2, 8, 4, 8}), separating E[4] (4 even torsion points) from
E[8] \ E[4] (4 odd order-8 torsion points).
Across 50 deterministic prime-subgroup points P_i = [k_i]B:
  (a) Tests all 8 shifts P_i + T (T in E[8]) = 400 coset checks:
      - On the 4 points of E[4] (200 checks): 200/200 pass is_equal, 200/200 have
        was_sq=True (in [2]E), 200/200 match ENCODE(P_i), and 200/200 DECODE roundtrip.
      - On the 4 odd order-8 points E[8] \ E[4] (200 checks): 0/200 pass is_equal,
        0/200 have was_sq=True (outside [2]E), and 0/200 match ENCODE(P_i),
        refuting the literal claim of invariance across all 8 points of E[8].
      - After the doubling map [2]: E -> [2]E: 400/400 of [2](P_i + T) for ALL 8
        points T in E[8] pass both is_equal([2]P_i, .) and ENCODE match!
  (b) Verifies 0/1225 false collisions among the 50 distinct prime-subgroup points
      (50/50 distinct encodings) and 50/50 exact Ristretto group-law compatibility
      on [2]E / E[4] (both under E[4]-shifts and DECODE-add-ENCODE roundtrips).
"""
import json
import random

# Exact Ed25519 parameters (RFC 8032 / RFC 9496)
P = (1 << 255) - 19
L = (1 << 252) + 27742317777372353535851937790883648493
D = (-121665 * pow(121666, P - 2, P)) % P
SQRT_M1 = pow(2, (P - 1) // 4, P)
assert (SQRT_M1 * SQRT_M1) % P == P - 1

INVSQRT_A_MINUS_D = pow(pow((-1 - D) % P, P - 2, P), (P + 3) // 8, P)
if (INVSQRT_A_MINUS_D * INVSQRT_A_MINUS_D * (-1 - D)) % P != 1:
    INVSQRT_A_MINUS_D = (INVSQRT_A_MINUS_D * SQRT_M1) % P
assert (INVSQRT_A_MINUS_D * INVSQRT_A_MINUS_D * (-1 - D)) % P == 1


def is_on_curve(pt) -> bool:
    x, y = pt
    return (-x * x + y * y - (1 + D * x * x * y * y)) % P == 0


# Extended twisted Edwards coordinates (X, Y, Z, T) with x=X/Z, y=Y/Z, x*y=T/Z
def ext_from_aff(pt):
    x, y = pt
    return (x, y, 1, (x * y) % P)


def aff_from_ext(ep):
    X, Y, Z, _ = ep
    zi = pow(Z, P - 2, P)
    return ((X * zi) % P, (Y * zi) % P)


def ext_add(p1, p2):
    X1, Y1, Z1, T1 = p1
    X2, Y2, Z2, T2 = p2
    A = ((Y1 - X1) * (Y2 - X2)) % P
    B = ((Y1 + X1) * (Y2 + X2)) % P
    C = (2 * D * T1 * T2) % P
    D_val = (2 * Z1 * Z2) % P
    E = (B - A) % P
    F = (D_val - C) % P
    G_val = (D_val + C) % P
    H = (B + A) % P
    return ((E * F) % P, (G_val * H) % P, (F * G_val) % P, (E * H) % P)


def ext_dbl(p1):
    X1, Y1, Z1, _ = p1
    A = (X1 * X1) % P
    B = (Y1 * Y1) % P
    C = (2 * Z1 * Z1) % P
    H = (A + B) % P
    t = (X1 + Y1) % P
    E = (H - t * t) % P
    G_val = (A - B) % P
    F = (C + G_val) % P
    return ((E * F) % P, (G_val * H) % P, (F * G_val) % P, (E * H) % P)


def ed_add(p1, p2):
    return aff_from_ext(ext_add(ext_from_aff(p1), ext_from_aff(p2)))


def ed_mul_unreduced(k: int, pt):
    """Exact unreduced binary double-and-add (never reduces k mod L)."""
    acc = (0, 1, 1, 0)
    addend = ext_from_aff(pt)
    n = k
    while n > 0:
        if n & 1:
            acc = ext_add(acc, addend)
        addend = ext_dbl(addend)
        n >>= 1
    return aff_from_ext(acc)


# Standard Ed25519 basepoint B
def derive_basepoint():
    By = (4 * pow(5, P - 2, P)) % P
    rhs = ((By * By - 1) * pow((D * By * By + 1) % P, P - 2, P)) % P
    Bx = pow(rhs, (P + 3) // 8, P)
    if (Bx * Bx) % P != rhs:
        Bx = (Bx * SQRT_M1) % P
    if Bx & 1:
        Bx = P - Bx
    return (Bx, By)


# ---------- RFC 9496 Ristretto255 ----------
def is_neg(x: int) -> bool:
    return (x % P) & 1 == 1


def sqrt_ratio_m1(u: int, v: int):
    u %= P
    v %= P
    v3 = (v * v * v) % P
    v7 = (v3 * v3 * v) % P
    r = (u * v3 * pow((u * v7) % P, (P - 5) // 8, P)) % P
    check = (v * r * r) % P
    correct_sign = check == u
    flipped_sign = check == (-u) % P
    flipped_i = check == ((-u) * SQRT_M1) % P
    if flipped_sign or flipped_i:
        r = (r * SQRT_M1) % P
    if is_neg(r):
        r = (-r) % P
    return (correct_sign or flipped_sign, r)


def ristretto_is_equal(p1, p2) -> bool:
    x1, y1 = p1
    x2, y2 = p2
    return ((x1 * y2 - y1 * x2) % P == 0) or ((y1 * y2 - x1 * x2) % P == 0)


def ristretto_encode(pt):
    """RFC 9496 Section 4.3.2 ENCODE; returns (was_square_in_2E, 32-byte encoding)."""
    x0, y0 = pt
    z0 = 1
    t0 = (x0 * y0) % P
    u1 = ((z0 + y0) * (z0 - y0)) % P
    u2 = t0
    was_sq, invsqrt = sqrt_ratio_m1(1, (u1 * u2 * u2) % P)
    den1 = (invsqrt * u1) % P
    den2 = (invsqrt * u2) % P
    z_inv = (den1 * den2 * t0) % P
    ix0 = (x0 * SQRT_M1) % P
    iy0 = (y0 * SQRT_M1) % P
    enchanted = (den1 * INVSQRT_A_MINUS_D) % P
    rotate = is_neg((t0 * z_inv) % P)
    x = iy0 if rotate else x0
    y = ix0 if rotate else y0
    den_inv = enchanted if rotate else den2
    if is_neg((x * z_inv) % P):
        y = (-y) % P
    s = (den_inv * (z0 - y)) % P
    if is_neg(s):
        s = (-s) % P
    return was_sq, s.to_bytes(32, "little")


def ristretto_decode(enc_bytes: bytes):
    """RFC 9496 Section 4.3.1 DECODE; returns affine point in [2]E or None."""
    s = int.from_bytes(enc_bytes, "little")
    if s >= P or is_neg(s):
        return None
    ss = (s * s) % P
    u1 = (1 - ss) % P
    u2 = (1 + ss) % P
    u2_sqr = (u2 * u2) % P
    v = (-(D * u1 * u1) - u2_sqr) % P
    was_sq, invsqrt = sqrt_ratio_m1(1, (v * u2_sqr) % P)
    den_x = (invsqrt * u2) % P
    den_y = (invsqrt * den_x * v) % P
    x = (2 * s * den_x) % P
    if is_neg(x):
        x = (-x) % P
    y = (u1 * den_y) % P
    t = (x * y) % P
    if (not was_sq) or is_neg(t) or y == 0:
        return None
    return (x, y)


def main() -> None:
    violations = 0
    rng = random.Random(20268674)

    # 1. Certify Ed25519 basepoint B (unreduced [L]B = O, [L-1]B = -B)
    B = derive_basepoint()
    neg_B = ((-B[0]) % P, B[1])
    b_on_curve = 1 if is_on_curve(B) else 0
    b_order_ok = 1 if (ed_mul_unreduced(L, B) == (0, 1) and ed_mul_unreduced(L - 1, B) == neg_B) else 0
    if not (b_on_curve and b_order_ok):
        violations += 1

    # 2. Explicitly enumerate all 8 points of E[8] via cofactor clearing [L]Q
    T8 = None
    for y in range(2, 100):
        rhs = ((y * y - 1) * pow((D * y * y + 1) % P, P - 2, P)) % P
        x = pow(rhs, (P + 3) // 8, P)
        if (x * x) % P != rhs:
            x = (x * SQRT_M1) % P
        if (x * x) % P != rhs:
            continue
        Q = (x, y)
        if not is_on_curve(Q):
            continue
        cand = ed_mul_unreduced(L, Q)
        if ed_mul_unreduced(4, cand) != (0, 1):
            T8 = cand
            break
    assert T8 is not None

    E8 = [ed_mul_unreduced(m, T8) for m in range(8)]
    e8_distinct = len(set(E8))
    e8_all_on_curve = sum(1 for t in E8 if is_on_curve(t))
    e8_annihilated = sum(1 for t in E8 if ed_mul_unreduced(8, t) == (0, 1))
    E4 = [E8[m] for m in (0, 2, 4, 6)]
    E8_odd = [E8[m] for m in (1, 3, 5, 7)]
    e4_exact_set_ok = 1 if set(E4) == {(0, 1), (0, P - 1), (SQRT_M1, 0), (P - SQRT_M1, 0)} else 0
    if e8_distinct != 8 or e8_all_on_curve != 8 or e8_annihilated != 8 or e4_exact_set_ok != 1:
        violations += 1

    # 3. Sample 50 distinct random prime-subgroup points P_i = [k_i]B
    n_pts = 50
    scalars = []
    seen_k = set()
    while len(scalars) < n_pts:
        k = rng.randrange(1, L)
        if k not in seen_k:
            seen_k.add(k)
            scalars.append(k)
    pts = [ed_mul_unreduced(k, B) for k in scalars]

    # (a) Coset invariance test across ALL 8 shifts of E[8] (400 total)
    e4_is_equal_ok = 0
    e4_was_sq_ok = 0
    e4_encode_match_ok = 0
    e4_decode_roundtrip_ok = 0

    e8_odd_is_equal_match = 0
    e8_odd_was_sq_true = 0
    e8_odd_encode_match = 0
    e8_odd_decode_matches_p = 0

    # Doubling map [2]: E -> [2]E collapses all 8 shifts of E[8] into the same E[4]-coset
    doubled_e8_is_equal_ok = 0
    doubled_e8_encode_match_ok = 0

    base_encs = []
    for pt in pts:
        sq0, enc0 = ristretto_encode(pt)
        base_encs.append(enc0)
        if not sq0:
            violations += 1

        # Test 4 even torsion shifts T in E[4]
        for t4 in E4:
            sh = ed_add(pt, t4)
            if ristretto_is_equal(pt, sh):
                e4_is_equal_ok += 1
            else:
                violations += 1
            sq, enc = ristretto_encode(sh)
            if sq:
                e4_was_sq_ok += 1
            else:
                violations += 1
            if enc == enc0:
                e4_encode_match_ok += 1
            else:
                violations += 1
            dec = ristretto_decode(enc)
            if dec is not None and ristretto_is_equal(dec, pt):
                e4_decode_roundtrip_ok += 1
            else:
                violations += 1

        # Test 4 odd order-8 torsion shifts T in E[8] \ E[4]
        for t8 in E8_odd:
            sh = ed_add(pt, t8)
            if ristretto_is_equal(pt, sh):
                e8_odd_is_equal_match += 1
            sq, enc = ristretto_encode(sh)
            if sq:
                e8_odd_was_sq_true += 1
            if enc == enc0:
                e8_odd_encode_match += 1
            dec = ristretto_decode(enc)
            if dec is not None and ristretto_is_equal(dec, pt):
                e8_odd_decode_matches_p += 1

        # Test doubling map [2](P + T) across ALL 8 shifts T in E[8]
        p2 = ed_add(pt, pt)
        sq2, enc2 = ristretto_encode(p2)
        if not sq2:
            violations += 1
        for t in E8:
            sh2 = ed_add(pt, t)
            sh2_dbl = ed_add(sh2, sh2)
            if ristretto_is_equal(p2, sh2_dbl):
                doubled_e8_is_equal_ok += 1
            else:
                violations += 1
            sq_d, enc_d = ristretto_encode(sh2_dbl)
            if sq_d and enc_d == enc2:
                doubled_e8_encode_match_ok += 1
            else:
                violations += 1

    # (b) Collision-freeness across all 50 distinct prime-subgroup points (1225 pairs)
    distinct_encodings = len(set(base_encs))
    pair_false_collisions = 0
    total_pairs = 0
    for i in range(n_pts):
        for j in range(i + 1, n_pts):
            total_pairs += 1
            if ristretto_is_equal(pts[i], pts[j]) or base_encs[i] == base_encs[j]:
                pair_false_collisions += 1
                violations += 1

    # (c) Prime-order group-law compatibility on [2]E / E[4] across 50 pairs
    group_law_e4_shift_ok = 0
    group_law_decode_add_ok = 0
    group_law_odd_pair_cancel_ok = 0
    for i in range(n_pts):
        j = (i + 1) % n_pts
        sum_ref = ed_add(pts[i], pts[j])
        _, enc_ref = ristretto_encode(sum_ref)

        # Shift both inputs by arbitrary E[4] elements
        t1 = E4[i % 4]
        t2 = E4[(i + 1) % 4]
        sum_sh = ed_add(ed_add(pts[i], t1), ed_add(pts[j], t2))
        sq_s, enc_s = ristretto_encode(sum_sh)
        if sq_s and enc_s == enc_ref and ristretto_is_equal(sum_sh, sum_ref):
            group_law_e4_shift_ok += 1
        else:
            violations += 1

        # Decode-Add-Encode roundtrip
        di = ristretto_decode(base_encs[i])
        dj = ristretto_decode(base_encs[j])
        sum_dec = ed_add(di, dj)
        sq_da, enc_da = ristretto_encode(sum_dec)
        if sq_da and enc_da == enc_ref:
            group_law_decode_add_ok += 1
        else:
            violations += 1

        # Two odd shifts sum to an even shift: (P_i + T8) + (P_j + T8) in (P_i+P_j) + E[4]
        o1 = E8_odd[i % 4]
        o2 = E8_odd[(i + 2) % 4]
        sum_odd2 = ed_add(ed_add(pts[i], o1), ed_add(pts[j], o2))
        sq_o2, enc_o2 = ristretto_encode(sum_odd2)
        if sq_o2 and enc_o2 == enc_ref:
            group_law_odd_pair_cancel_ok += 1
        else:
            violations += 1

    res = {
        "b_on_curve": b_on_curve,
        "b_order_ok": b_order_ok,
        "distinct_encodings": distinct_encodings,
        "doubled_e8_encode_match_ok": doubled_e8_encode_match_ok,
        "doubled_e8_is_equal_ok": doubled_e8_is_equal_ok,
        "e4_decode_roundtrip_ok": e4_decode_roundtrip_ok,
        "e4_encode_match_ok": e4_encode_match_ok,
        "e4_exact_set_ok": e4_exact_set_ok,
        "e4_is_equal_ok": e4_is_equal_ok,
        "e4_was_sq_ok": e4_was_sq_ok,
        "e8_all_on_curve": e8_all_on_curve,
        "e8_annihilated": e8_annihilated,
        "e8_distinct": e8_distinct,
        "e8_odd_decode_matches_p": e8_odd_decode_matches_p,
        "e8_odd_encode_match": e8_odd_encode_match,
        "e8_odd_is_equal_match": e8_odd_is_equal_match,
        "e8_odd_was_sq_true": e8_odd_was_sq_true,
        "group_law_decode_add_ok": group_law_decode_add_ok,
        "group_law_e4_shift_ok": group_law_e4_shift_ok,
        "group_law_odd_pair_cancel_ok": group_law_odd_pair_cancel_ok,
        "n_pts": n_pts,
        "pair_false_collisions": pair_false_collisions,
        "total_e4_checks": n_pts * 4,
        "total_e8_checks": n_pts * 8,
        "total_e8_odd_checks": n_pts * 4,
        "total_pairs": total_pairs,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()

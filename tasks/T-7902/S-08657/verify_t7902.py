#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7902: RFC 7748 X25519 ladder,
Curve25519-to-Weierstrass birational equivalence, and quadratic-twist safety.

All Curve25519 / RFC 7748 constants and test vectors are inline.  The script
uses only the Python standard library and emits a flat timing-free scalar
ECDLP_RESULT_JSON.  It is an arithmetic/protocol verification only; no ECDLP
complexity or security claim is made.
"""
import json
import random

# --- Inline Curve25519 / RFC 7748 parameters ---
P = (1 << 255) - 19
A = 486662
A24 = 121665  # RFC 7748 convention: a24 = (A - 2) / 4
BASE_U = 9
# Even-y basepoint on y^2 = x^3 + A*x^2 + x over F_p (u=9)
BASE_Y = 14781619447589544791020593568409986887264606134616475288964881837755586237401
# Curve25519 main prime-subgroup order and twist prime order r' with #E' = 4*r'
L = (1 << 252) + 27742317777372353535851937790883648493
R_TWIST = (2 * (P + 1) - 8 * L) // 4
R_TWIST_HEX = "0x1fffffffffffffffffffffffffffffffd6420c42ba10c6534fdb39cb4614581d"

# RFC 7748 Section 6.1 X25519 test vectors
RFC_VECTORS = [
    (
        "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4",
        "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c",
        "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552",
    ),
    (
        "4b66e9d4d1b4673c5ad22691957d6af5c11b6421e0ea01d42ca4169e7918ba0d",
        "e5210f12786811d3f4b7959d0538ae2c31dbe7106fc03c3efc4cd549c715a493",
        "95cbde9476e8907d7aade45cb4b873f88b595a68799fa152e6f8f7647aac7957",
    ),
]
RFC_ITER1_EXPECTED = "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"
RFC_ITER1000_EXPECTED = "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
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


def clamp_scalar_bytes(k_bytes: bytes) -> bytes:
    if len(k_bytes) != 32:
        raise ValueError("scalar must be 32 bytes")
    kb = bytearray(k_bytes)
    kb[0] &= 248
    kb[31] &= 127
    kb[31] |= 64
    return bytes(kb)


def decode_u(u_bytes: bytes) -> int:
    if len(u_bytes) != 32:
        raise ValueError("u-coordinate must be 32 bytes")
    ub = bytearray(u_bytes)
    ub[31] &= 127  # RFC 7748 decodeUCoordinate masks the high bit for Curve25519
    return int.from_bytes(ub, "little") % P


def cswap(swap: int, a: int, b: int):
    if swap:
        return b, a
    return a, b


def ladder_projective_raw(k: int, u: int):
    """Raw Curve25519 Montgomery ladder on u, returning (X, Z) projective.

    Uses RFC 7748 xDBL/xADD formulas with a24 = (A - 2)/4 = 121665.
    """
    if k < 0:
        k = -k
    u %= P
    x_1 = u
    x_2, z_2 = 1, 0
    x_3, z_3 = u, 1
    swap = 0
    for t in range(254, -1, -1):
        k_t = (k >> t) & 1
        swap ^= k_t
        x_2, x_3 = cswap(swap, x_2, x_3)
        z_2, z_3 = cswap(swap, z_2, z_3)
        swap = k_t

        a_sum = (x_2 + z_2) % P
        aa = (a_sum * a_sum) % P
        b_diff = (x_2 - z_2) % P
        bb = (b_diff * b_diff) % P
        e = (aa - bb) % P
        c = (x_3 + z_3) % P
        d = (x_3 - z_3) % P
        da = (d * a_sum) % P
        cb = (c * b_diff) % P
        x_3 = pow((da + cb) % P, 2, P)
        z_3 = (x_1 * pow((da - cb) % P, 2, P)) % P
        x_2 = (aa * bb) % P
        z_2 = (e * (aa + A24 * e)) % P

    x_2, x_3 = cswap(swap, x_2, x_3)
    z_2, z_3 = cswap(swap, z_2, z_3)
    return x_2, z_2


def ladder_x_raw(k: int, u: int) -> int:
    X, Z = ladder_projective_raw(k, u)
    return (X * pow(Z, P - 2, P)) % P


def x25519(k_bytes: bytes, u_bytes: bytes) -> bytes:
    k_clamped = int.from_bytes(clamp_scalar_bytes(k_bytes), "little")
    u = decode_u(u_bytes)
    X, Z = ladder_projective_raw(k_clamped, u)
    out = (X * pow(Z, P - 2, P)) % P
    return out.to_bytes(32, "little")


def hex32(s: str) -> bytes:
    b = bytes.fromhex(s)
    if len(b) != 32:
        raise ValueError("expected 32-byte hex")
    return b


def mont_add_aff(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * A * x1 + 1) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - A - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def mont_mul_aff(k: int, Pt):
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = mont_add_aff(res, cur)
        cur = mont_add_aff(cur, cur)
        k >>= 1
    return res


# Short Weierstrass image from T-7901's integral Montgomery-to-Weierstrass map
def weier_params():
    aw = (27 * (3 - A * A)) % P
    bw = (27 * (2 * A ** 3 - 9 * A)) % P
    return aw, bw


AW, BW = weier_params()


def mont_to_weier_point(pt):
    if pt is None:
        return None
    x, y = pt
    return ((9 * x + 3 * A) % P, (27 * y) % P)


def weier_inv_x(XW: int) -> int:
    return ((XW - 3 * A) * pow(9, -1, P)) % P


def weier_add_aff(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + AW) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def weier_mul_aff(k: int, Pt):
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = weier_add_aff(res, cur)
        cur = weier_add_aff(cur, cur)
        k >>= 1
    return res


def main() -> None:
    violations = 0

    # Curve/parameter sanity checks
    if (BASE_Y * BASE_Y - (BASE_U ** 3 + A * BASE_U ** 2 + BASE_U)) % P != 0:
        violations += 1
    if (4 * A24) % P != (A - 2) % P:
        violations += 1
    if R_TWIST.bit_length() != 253 or not is_probable_prime(R_TWIST):
        violations += 1
    twist_hex_matches = (hex(R_TWIST) == R_TWIST_HEX)
    if not twist_hex_matches:
        violations += 1
    if 4 * R_TWIST != 2 * (P + 1) - 8 * L:
        violations += 1

    # (1) RFC 7748 Section 6.1 vectors, including clamping and iteration
    rfc_matches = 0
    for k_hex, u_hex, expected_hex in RFC_VECTORS:
        got = x25519(hex32(k_hex), hex32(u_hex))
        if got == hex32(expected_hex):
            rfc_matches += 1
        else:
            violations += 1

    # Clamping check: canonical RFC vector 1 clamped bytes have expected bits.
    clamped = clamp_scalar_bytes(hex32(RFC_VECTORS[0][0]))
    if (clamped[0] & 7) == 0 and (clamped[31] & 128) == 0 and (clamped[31] & 64) == 64:
        clamping_ok = True
    else:
        clamping_ok = False
        violations += 1

    # RFC 7748 Section 5.2 iterated test vector: k = u = 9; after 1 and 1000 iterations.
    k_it = bytes([9] + [0] * 31)
    u_it = bytes([9] + [0] * 31)
    iter1 = x25519(k_it, u_it)
    k_it, u_it = iter1, k_it
    # Continue to 1000 iterations total (already did one)
    for _ in range(999):
        nxt = x25519(k_it, u_it)
        u_it, k_it = k_it, nxt
    # After each iteration RFC sets (k,u) = (X25519(k,u), k)
    iter1000 = k_it
    iter1_ok = iter1 == hex32(RFC_ITER1_EXPECTED)
    iter1000_ok = iter1000 == hex32(RFC_ITER1000_EXPECTED)
    if not iter1_ok:
        violations += 1
    if not iter1000_ok:
        violations += 1

    # (2) 30 deterministic Montgomery-vs-Weierstrass scalar multiplications
    rng = random.Random(79022026)
    scalar_checks = 30
    weier_checks = 0
    inverse_map_x_checks = 0
    G_mont = (BASE_U, BASE_Y)
    G_weier = mont_to_weier_point(G_mont)
    if (G_weier[1] * G_weier[1] - (pow(G_weier[0], 3, P) + AW * G_weier[0] + BW)) % P != 0:
        violations += 1

    for _ in range(scalar_checks):
        k = rng.randrange(1, (1 << 252))
        x_lad = ladder_x_raw(k, BASE_U)
        P_k = mont_mul_aff(k, G_mont)
        W_k = weier_mul_aff(k, G_weier)
        if P_k is not None:
            x_mont = P_k[0]
            X_from_mont = (9 * x_mont + 3 * A) % P
            # The Weierstrass x-coordinate should equal the mapped Montgomery x,
            # equivalently inverse_map_x(X_W) equals the ladder x-coordinate.
            if x_mont == x_lad and W_k is not None and W_k[0] == X_from_mont:
                weier_checks += 1
            else:
                violations += 1
            if W_k is not None and weier_inv_x(W_k[0]) == x_lad:
                inverse_map_x_checks += 1
            else:
                violations += 1
        else:
            violations += 1

    # (3) Quadratic-twist safety: find 10 non-square x's and check [4*r']P_twist=O
    twist_target = 10
    twist_non_square_count = 0
    twist_annihilated = 0
    twist_candidates_checked = 0
    cand = 1
    while twist_non_square_count < twist_target:
        x = (cand * 0x9E3779B97F4A7C15 + 0xD1B54A32D192ED03) % P
        cand += 1
        if x == 0:
            continue
        rhs = (pow(x, 3, P) + A * pow(x, 2, P) + x) % P
        twist_candidates_checked += 1
        leg = pow(rhs, (P - 1) // 2, P)
        if leg == P - 1:
            X, Z = ladder_projective_raw(4 * R_TWIST, x)
            if Z % P == 0:
                twist_annihilated += 1
            else:
                violations += 1
            twist_non_square_count += 1
        if twist_candidates_checked > 500:
            break

    if twist_non_square_count != twist_target:
        violations += 1

    out = {
        "task": "T-7902",
        "ok": violations == 0,
        "violations": violations,
        "curve25519_parameters_inline": True,
        "a24_rfc_7748_121665": A24,
        "rfc7748_section61_vectors_matched": rfc_matches,
        "rfc7748_section61_vectors_tested": 2,
        "scalar_clamping_checked": clamping_ok,
        "rfc7748_iter1_matched": iter1_ok,
        "rfc7748_iter1000_matched": iter1000_ok,
        "weierstrass_scalar_checks": scalar_checks,
        "weierstrass_x_map_matches": weier_checks,
        "weierstrass_inverse_x_matches": inverse_map_x_checks,
        "twist_r_prime_bits": R_TWIST.bit_length(),
        "twist_r_prime_hex": R_TWIST_HEX,
        "twist_r_prime_hex_matches": twist_hex_matches,
        "twist_order_is_4r": (4 * R_TWIST == 2 * (P + 1) - 8 * L),
        "twist_x_non_square_checked": twist_non_square_count,
        "twist_x_annihilated_by_4r": twist_annihilated,
        "twist_candidates_scanned": twist_candidates_checked,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7902 X25519: rfc6.1={rfc_matches}/2 clamp={clamping_ok} iter1={iter1_ok} "
        f"iter1000={iter1000_ok}; weier={weier_checks}/{scalar_checks} "
        f"invx={inverse_map_x_checks}/{scalar_checks}; twist={twist_annihilated}/{twist_target} "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

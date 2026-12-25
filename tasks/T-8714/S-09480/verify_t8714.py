#!/usr/bin/env python3
r"""Falsifiable verifier for T-8714:
RFC 9380 Simplified SWU map on j != 0, 1728 curves over p == 3 (mod 4):
  - Exhaustive check over EVERY u in F_p for p in {1019, 2027, 4091} on
    E: y^2 = x^3 - 3x + 5 with Z = -1 (plus RFC 9380 compliant Z cross-check
    for p = 2027 where g(b/(Z*a)) is a square).
  - Exact NIST P-256 certification (unreduced [n]G = O, [n - 1]G = -G) and
    200 deterministic random inputs for both Z = -1 and RFC 9380 Z = -10.

Pure Python stdlib, deterministic seed = 8714.
"""

from collections import Counter
import json
import random
import sys
import time

SEED = 8714
SMALL_PRIMES = (1019, 2027, 4091)
SMALL_A = -3
SMALL_B = 5
Z_DEFAULT = -1

# Exact NIST P-256 (secp256r1) parameters
P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = P256_P - 3
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
P256_GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
P256_G = (P256_GX, P256_GY)
P256_Z_RFC9380 = -10
P256_TRIALS = 200


def is_probable_prime_det(m: int) -> bool:
    if m < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for b in bases:
        if m == b:
            return True
        if m % b == 0:
            return False
    d = m - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
        x = pow(a, d, m)
        if x == 1 or x == m - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % m
            if x == m - 1:
                break
        else:
            return False
    return True


def eval_g(x: int, a: int, b: int, p: int) -> int:
    return (pow(x, 3, p) + a * x + b) % p


def legendre(v: int, p: int) -> int:
    v %= p
    if v == 0:
        return 0
    r = pow(v, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod_3mod4(v: int, p: int):
    """Exact square root for p == 3 (mod 4), returning None if non-square."""
    v %= p
    if v == 0:
        return 0
    r = pow(v, (p + 1) // 4, p)
    return r if (r * r) % p == v else None


def on_curve(pt, a: int, b: int, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < p and 0 <= y < p and (y * y - eval_g(x, a, b, p)) % p == 0


def ec_neg(pt, p: int):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % p)


def jac_dbl_a_minus3(jpt, p: int):
    """Jacobian doubling for a = -3 mod p."""
    x1, y1, z1 = jpt
    if z1 == 0 or y1 == 0:
        return (1, 1, 0)
    z1_sq = (z1 * z1) % p
    y1_sq = (y1 * y1) % p
    s = (4 * x1 * y1_sq) % p
    m = (3 * (x1 - z1_sq) * (x1 + z1_sq)) % p
    x3 = (m * m - 2 * s) % p
    y3 = (m * (s - x3) - 8 * y1_sq * y1_sq) % p
    z3 = (2 * y1 * z1) % p
    return (x3, y3, z3)


def jac_add_mixed(jpt, apt, p: int):
    x1, y1, z1 = jpt
    x2, y2 = apt
    if z1 == 0:
        return (x2, y2, 1)
    z1_sq = (z1 * z1) % p
    u2 = (x2 * z1_sq) % p
    s2 = (y2 * z1_sq % p * z1) % p
    if u2 == x1:
        if s2 == y1:
            return jac_dbl_a_minus3(jpt, p)
        return (1, 1, 0)
    h = (u2 - x1) % p
    r = (s2 - y1) % p
    h2 = (h * h) % p
    h3 = (h2 * h) % p
    u1h2 = (x1 * h2) % p
    x3 = (r * r - h3 - 2 * u1h2) % p
    y3 = (r * (u1h2 - x3) - y1 * h3) % p
    z3 = (z1 * h) % p
    return (x3, y3, z3)


def jac_to_aff(jpt, p: int):
    x, y, z = jpt
    if z == 0:
        return None
    iz = pow(z, -1, p)
    iz2 = (iz * iz) % p
    iz3 = (iz2 * iz) % p
    return ((x * iz2) % p, (y * iz3) % p)


def jac_mul_unreduced_p256(k: int, apt):
    """Unreduced binary double-and-add on NIST P-256 (NEVER reduces k mod n)."""
    acc = (1, 1, 0)
    for bit in bin(k)[2:]:
        acc = jac_dbl_a_minus3(acc, P256_P)
        if bit == "1":
            acc = jac_add_mixed(acc, apt, P256_P)
    return jac_to_aff(acc, P256_P)


def simplified_swu_step(u: int, a: int, b: int, z: int, p: int):
    """RFC 9380 Section 6.6.2 Simplified SWU map.
    Returns (point_or_None, is_exceptional, identity_holds, opposite_leg_holds).
    """
    a_p = a % p
    b_p = b % p
    z_p = z % p
    u_p = u % p
    u2 = (u_p * u_p) % p
    zu2 = (z_p * u2) % p
    tv1 = (zu2 * zu2 + zu2) % p  # Z^2 * u^4 + Z * u^2

    inv_a = pow(a_p, -1, p)
    if tv1 == 0:
        # Exceptional input: RFC 9380 fallback x1 = b / (Z * a)
        x1 = (b_p * pow((z_p * a_p) % p, -1, p)) % p
        x2 = (zu2 * x1) % p
        gx1 = eval_g(x1, a_p, b_p, p)
        gx2 = eval_g(x2, a_p, b_p, p)
        y1 = sqrt_mod_3mod4(gx1, p)
        if y1 is not None:
            x, y = x1, y1
        else:
            y2 = sqrt_mod_3mod4(gx2, p)
            if y2 is None:
                return None, True, False, False
            x, y = x2, y2
        if (u_p & 1) != (y & 1):
            y = (-y) % p
        return (x, y), True, False, False

    # Non-exceptional input: x1 = -(b/a) * (1 + 1 / (Z^2*u^4 + Z*u^2)), x2 = Z*u^2*x1
    x1 = ((-b_p) * inv_a % p * (1 + pow(tv1, -1, p))) % p
    x2 = (zu2 * x1) % p
    gx1 = eval_g(x1, a_p, b_p, p)
    gx2 = eval_g(x2, a_p, b_p, p)

    # Check g(x2) == (Z*u^2)^3 * g(x1) mod p
    id_holds = (gx2 == (pow(zu2, 3, p) * gx1) % p)
    l1 = legendre(gx1, p)
    l2 = legendre(gx2, p)
    opp_leg = (l1 == 0 and l2 == 0) or (l2 == -l1)

    y1 = sqrt_mod_3mod4(gx1, p)
    if y1 is not None:
        x, y = x1, y1
    else:
        y2 = sqrt_mod_3mod4(gx2, p)
        if y2 is None:
            return None, False, id_holds, opp_leg
        x, y = x2, y2

    # RFC 9380 sign adjustment: sgn0(u) == sgn0(y)
    if (u_p & 1) != (y & 1):
        y = (-y) % p
    return (x, y), False, id_holds, opp_leg


def count_curve_order(a: int, b: int, p: int) -> int:
    cnt = 1  # point at infinity
    for x in range(p):
        leg = legendre(eval_g(x, a, b, p), p)
        if leg == 0:
            cnt += 1
        elif leg == 1:
            cnt += 2
    return cnt


def find_rfc9380_valid_z(a: int, b: int, p: int) -> int:
    """Find smallest negative Z = -1, -2, ... (RFC 9380 convention) such that
    Z is non-square mod p and g(b / (Z * a)) is a square mod p."""
    for mag in range(1, p):
        z = -mag
        zp = z % p
        if legendre(zp, p) != -1:
            continue
        x_exc = ((b % p) * pow((zp * (a % p)) % p, -1, p)) % p
        if legendre(eval_g(x_exc, a, b, p), p) == 1:
            return z
    raise ValueError("No valid RFC 9380 Z found")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    out = {
        "seed": SEED,
        "small_a": SMALL_A,
        "small_b": SMALL_B,
        "z_default": Z_DEFAULT,
    }

    total_small_inputs = 0
    total_small_nonexc = 0
    total_small_nonexc_on_curve = 0
    total_small_nonexc_id_ok = 0
    total_small_nonexc_opp_leg_ok = 0
    global_max_fiber = 0

    # 1. Exhaustive evaluation on p in {1019, 2027, 4091} with Z = -1
    for p in SMALL_PRIMES:
        prefix = f"p{p}"
        p_prime = is_probable_prime_det(p)
        p_3mod4 = (p % 4 == 3)
        disc = (-16 * (4 * (SMALL_A ** 3) + 27 * (SMALL_B ** 2))) % p
        nonsing = (disc != 0)
        z_nonsq = (legendre(Z_DEFAULT, p) == -1)
        if not all([p_prime, p_3mod4, nonsing, z_nonsq]):
            violations += 1

        order = count_curve_order(SMALL_A, SMALL_B, p)
        x_exc = ((SMALL_B % p) * pow((Z_DEFAULT * SMALL_A) % p, -1, p)) % p
        exc_g_is_sq = (legendre(eval_g(x_exc, SMALL_A, SMALL_B, p), p) >= 0)

        fibers = Counter()
        nonexc_cnt = 0
        nonexc_on_curve = 0
        nonexc_id_ok = 0
        nonexc_opp_ok = 0
        exc_cnt = 0
        exc_on_curve = 0

        for u in range(p):
            pt, is_exc, id_ok, opp_ok = simplified_swu_step(
                u, SMALL_A, SMALL_B, Z_DEFAULT, p
            )
            if is_exc:
                exc_cnt += 1
                if pt is not None and on_curve(pt, SMALL_A, SMALL_B, p):
                    exc_on_curve += 1
                    fibers[pt] += 1
            else:
                nonexc_cnt += 1
                if id_ok:
                    nonexc_id_ok += 1
                else:
                    violations += 1
                if opp_ok:
                    nonexc_opp_ok += 1
                else:
                    violations += 1
                if pt is not None and on_curve(pt, SMALL_A, SMALL_B, p):
                    nonexc_on_curve += 1
                    fibers[pt] += 1
                else:
                    violations += 1

        hist = Counter(fibers.values())
        max_fib = max(fibers.values()) if fibers else 0
        if max_fib > 4:
            violations += 1
        global_max_fiber = max(global_max_fiber, max_fib)
        img_size = len(fibers)
        cov = round(img_size / order, 6)

        out.update({
            f"{prefix}_is_prime": p_prime,
            f"{prefix}_3mod4": p_3mod4,
            f"{prefix}_nonsingular": nonsing,
            f"{prefix}_curve_order": order,
            f"{prefix}_exc_g_is_square": exc_g_is_sq,
            f"{prefix}_nonexc_inputs": nonexc_cnt,
            f"{prefix}_nonexc_on_curve": nonexc_on_curve,
            f"{prefix}_nonexc_identity_ok": nonexc_id_ok,
            f"{prefix}_nonexc_opp_leg_ok": nonexc_opp_ok,
            f"{prefix}_exc_inputs": exc_cnt,
            f"{prefix}_exc_on_curve": exc_on_curve,
            f"{prefix}_image_size": img_size,
            f"{prefix}_coverage_frac": cov,
            f"{prefix}_max_fiber": max_fib,
            f"{prefix}_fiber_1": hist.get(1, 0),
            f"{prefix}_fiber_2": hist.get(2, 0),
            f"{prefix}_fiber_3": hist.get(3, 0),
            f"{prefix}_fiber_4": hist.get(4, 0),
        })

        total_small_inputs += p
        total_small_nonexc += nonexc_cnt
        total_small_nonexc_on_curve += nonexc_on_curve
        total_small_nonexc_id_ok += nonexc_id_ok
        total_small_nonexc_opp_leg_ok += nonexc_opp_ok

    # Cross-check p = 2027 with RFC-9380-compliant Z (where g(b/(Z*a)) IS a square):
    # confirms 2027/2027 = 100% including u = 0!
    z_2027_rfc = find_rfc9380_valid_z(SMALL_A, SMALL_B, 2027)
    p2027_rfc_all_ok = 0
    p2027_rfc_fibers = Counter()
    for u in range(2027):
        pt, _, _, _ = simplified_swu_step(u, SMALL_A, SMALL_B, z_2027_rfc, 2027)
        if pt is not None and on_curve(pt, SMALL_A, SMALL_B, 2027):
            p2027_rfc_all_ok += 1
            p2027_rfc_fibers[pt] += 1
        else:
            violations += 1
    p2027_rfc_max_fib = max(p2027_rfc_fibers.values())
    if p2027_rfc_max_fib > 4:
        violations += 1

    # 2. Exact NIST P-256 certification + 200 seeded inputs (Z = -1 and RFC 9380 Z = -10)
    p256_p_prime = is_probable_prime_det(P256_P)
    p256_n_prime = is_probable_prime_det(P256_N)
    p256_3mod4 = (P256_P % 4 == 3)
    p256_g_on_curve = on_curve(P256_G, P256_A, P256_B, P256_P)
    p256_ng_o = (jac_mul_unreduced_p256(P256_N, P256_G) is None)
    p256_nm1g_neg = (jac_mul_unreduced_p256(P256_N - 1, P256_G) == ec_neg(P256_G, P256_P))
    p256_z_m1_nonsq = (legendre(-1, P256_P) == -1)
    p256_z_m10_nonsq = (legendre(P256_Z_RFC9380, P256_P) == -1)
    if not all([
        p256_p_prime, p256_n_prime, p256_3mod4, p256_g_on_curve,
        p256_ng_o, p256_nm1g_neg, p256_z_m1_nonsq, p256_z_m10_nonsq,
    ]):
        violations += 1

    # Check 200 random non-exceptional inputs on NIST P-256 for BOTH Z = -1 and Z = -10
    p256_m1_on_curve = 0
    p256_m1_id_ok = 0
    p256_m1_opp_ok = 0
    p256_m10_on_curve = 0
    p256_m10_id_ok = 0
    p256_m10_opp_ok = 0

    for _ in range(P256_TRIALS):
        u = rng.randrange(2, P256_P - 1)
        pt1, exc1, id1, opp1 = simplified_swu_step(u, P256_A, P256_B, -1, P256_P)
        if (not exc1) and pt1 is not None and on_curve(pt1, P256_A, P256_B, P256_P):
            p256_m1_on_curve += 1
        else:
            violations += 1
        if id1:
            p256_m1_id_ok += 1
        else:
            violations += 1
        if opp1:
            p256_m1_opp_ok += 1
        else:
            violations += 1

        pt10, exc10, id10, opp10 = simplified_swu_step(
            u, P256_A, P256_B, P256_Z_RFC9380, P256_P
        )
        if (not exc10) and pt10 is not None and on_curve(pt10, P256_A, P256_B, P256_P):
            p256_m10_on_curve += 1
        else:
            violations += 1
        if id10:
            p256_m10_id_ok += 1
        else:
            violations += 1
        if opp10:
            p256_m10_opp_ok += 1
        else:
            violations += 1

    # Also test exceptional u = 0 on NIST P-256 under both Z = -1 and Z = -10
    pt_p256_u0_m1, _, _, _ = simplified_swu_step(0, P256_A, P256_B, -1, P256_P)
    pt_p256_u0_m10, _, _, _ = simplified_swu_step(0, P256_A, P256_B, P256_Z_RFC9380, P256_P)
    p256_u0_m1_ok = (pt_p256_u0_m1 is not None and on_curve(pt_p256_u0_m1, P256_A, P256_B, P256_P))
    p256_u0_m10_ok = (pt_p256_u0_m10 is not None and on_curve(pt_p256_u0_m10, P256_A, P256_B, P256_P))
    if not (p256_u0_m1_ok and p256_u0_m10_ok):
        violations += 1

    out.update({
        "total_small_inputs": total_small_inputs,
        "total_small_nonexc": total_small_nonexc,
        "total_small_nonexc_on_curve": total_small_nonexc_on_curve,
        "total_small_nonexc_identity_ok": total_small_nonexc_id_ok,
        "total_small_nonexc_opp_leg_ok": total_small_nonexc_opp_leg_ok,
        "global_max_fiber": global_max_fiber,
        "p2027_rfc9380_valid_z": z_2027_rfc,
        "p2027_rfc9380_all_on_curve": p2027_rfc_all_ok,
        "p2027_rfc9380_max_fiber": p2027_rfc_max_fib,
        "p256_p_hex": hex(P256_P),
        "p256_n_hex": hex(P256_N),
        "p256_p_prime": p256_p_prime,
        "p256_n_prime": p256_n_prime,
        "p256_3mod4": p256_3mod4,
        "p256_g_on_curve": p256_g_on_curve,
        "p256_unreduced_ng_o": p256_ng_o,
        "p256_unreduced_nm1g_neg": p256_nm1g_neg,
        "p256_trials": P256_TRIALS,
        "p256_z_m1_on_curve": p256_m1_on_curve,
        "p256_z_m1_identity_ok": p256_m1_id_ok,
        "p256_z_m1_opp_leg_ok": p256_m1_opp_ok,
        "p256_z_m10_on_curve": p256_m10_on_curve,
        "p256_z_m10_identity_ok": p256_m10_id_ok,
        "p256_z_m10_opp_leg_ok": p256_m10_opp_ok,
        "p256_u0_m1_ok": p256_u0_m1_ok,
        "p256_u0_m10_ok": p256_u0_m10_ok,
        "violations": violations,
    })

    elapsed = time.perf_counter() - t0
    print(f"T-8714 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

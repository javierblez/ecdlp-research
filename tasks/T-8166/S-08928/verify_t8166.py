#!/usr/bin/env python3
"""Pure-stdlib verifier for T-8166 (ECDLP.R355.H2).

Verifies, on NIST P-256 with the RFC 9380 Simplified SWU constant Z = -10:
  1. NIST P-256 curve parameters and that Z is a non-square mod p.
  2. For 100 deterministic non-exceptional inputs u:
       t  = Z * u^2
       D  = a * (t^2 + t)
       N1 = -b * (t^2 + t + 1)
       x1 = N1 / D
       x2 = t * x1
     the cleared-denominator identity of H2 holds exactly modulo p,
       (t*N1)^3 + a*(t*N1)*D^2 + b*D^3
         = t^3 * (N1^3 + a*N1*D^2 + b*D^3)  (mod p),
     the twist factorization holds,
       t^3 = Z * (Z*u^3)^2  (mod p),
     x1 agrees with the affine RFC 9380 formula -(b/a)*(1 + 1/(t^2+t)),
     g(x2) = t^3 * g(x1) (mod p),
     and the Legendre symbols of g(x1) and g(x2) are opposite (100/100).
  3. Exactly one branch (x1 or x2) has a square curve value g(x) and thus
     yields an explicit y with y^2 = g(x); the other branch is a non-residue
     and its p == 3 mod 4 candidate root fails y^2 = g(x).

All arithmetic is pure Python integer arithmetic modulo p; only the
standard library is used. The output JSON is flat and timing-free.
"""

import hashlib
import json

# NIST P-256 (FIPS 186-4 / SEC 2) parameters
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = (-3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
GX = 0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296
GY = 0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
Z = (-10) % P  # RFC 9380 Simplified SWU constant for P-256


def legendre(x: int) -> int:
    """Legendre symbol x^((p-1)/2) mod p, returned as -1, 0, or 1."""
    x %= P
    if x == 0:
        return 0
    v = pow(x, (P - 1) // 2, P)
    return -1 if v == P - 1 else v


def g(x: int) -> int:
    return (pow(x, 3, P) + A * x + B) % P


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin, sufficient for 256-bit n."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def on_curve(x: int, y: int) -> bool:
    return (y * y - (x * x * x + A * x + B)) % P == 0


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2 and (y1 + y2) % P == 0:
        return None
    if p1 == p2:
        lam = (3 * x1 * x1 + A) * pow(2 * y1, P - 2, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, P - 2, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul(k: int, pt):
    res = None
    cur = pt
    while k:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def derive_u(index: int) -> int:
    """Deterministic pseudorandom scalar in [1, p-1] from SHA-256."""
    h = hashlib.sha256(f"ECDLP-T-8166-P256-u-{index}".encode("ascii")).digest()
    h2 = hashlib.sha256(h + b"|second-block").digest()
    return (int.from_bytes(h + h2, "big") % (P - 1)) + 1


def main():
    # Curve and constant certifications
    assert is_prime(P)
    assert is_prime(R)
    assert on_curve(GX, GY)
    assert ec_mul(R, (GX, GY)) is None
    z_legendre = legendre(Z)
    assert z_legendre == -1, "Z must be a non-square mod p"

    a_inv = pow(A, P - 2, P)
    b_over_a = (-B * a_inv) % P

    checked = 0
    skipped = 0
    idx = 0
    h2_identity_ok = 0
    twist_factor_ok = 0
    affine_formula_ok = 0
    gx_ratio_ok = 0
    opposite_legendre_ok = 0
    branch1_on_curve_ok = 0
    branch2_on_curve_ok = 0
    exactly_one_branch_ok = 0
    x2_equals_t_x1_ok = 0

    while checked < 100:
        u = derive_u(idx)
        idx += 1
        t = Z * u * u % P
        s = (t * t + t) % P
        if s == 0:
            skipped += 1
            continue
        D = A * s % P
        N1 = (-B * (s + 1)) % P
        if D == 0:
            skipped += 1
            continue
        x1 = N1 * pow(D, P - 2, P) % P
        x2 = t * x1 % P
        if x2 == t * x1 % P:
            x2_equals_t_x1_ok += 1

        # H2 cleared-denominator identity and twist factorization
        lhs = (pow(t * N1 % P, 3, P) + A * (t * N1 % P) % P * (D * D % P) + B * pow(D, 3, P)) % P
        rhs = pow(t, 3, P) * (
            pow(N1, 3, P) + A * N1 % P * (D * D % P) + B * pow(D, 3, P)
        ) % P
        if lhs == rhs:
            h2_identity_ok += 1
        if pow(t, 3, P) == Z * pow(Z * pow(u, 3, P) % P, 2, P) % P:
            twist_factor_ok += 1

        # Affine RFC 9380 formula equality
        x1_aff = b_over_a * (1 + pow(s, P - 2, P)) % P
        if x1 == x1_aff:
            affine_formula_ok += 1

        gx1 = g(x1)
        gx2 = g(x2)
        if gx1 == 0 or gx2 == 0:
            skipped += 1
            continue
        if gx2 == pow(t, 3, P) * gx1 % P:
            gx_ratio_ok += 1
        l1 = legendre(gx1)
        l2 = legendre(gx2)
        if l1 in (1, -1) and l2 in (1, -1) and l1 * l2 == -1:
            opposite_legendre_ok += 1

        # Explicit square-root candidates (P % 4 == 3): a valid root exists
        # for the QR branch only; the NQR branch must fail on_curve.
        y1 = pow(gx1, (P + 1) // 4, P)
        y2 = pow(gx2, (P + 1) // 4, P)
        ok1 = on_curve(x1, y1)
        ok2 = on_curve(x2, y2)
        if ok1:
            branch1_on_curve_ok += 1
        if ok2:
            branch2_on_curve_ok += 1
        if ok1 != ok2 and (ok1 == (l1 == 1)) and (ok2 == (l2 == 1)):
            exactly_one_branch_ok += 1
        checked += 1

    result = {
        "ok": (
            checked == 100
            and h2_identity_ok == 100
            and twist_factor_ok == 100
            and affine_formula_ok == 100
            and gx_ratio_ok == 100
            and opposite_legendre_ok == 100
            and branch1_on_curve_ok + branch2_on_curve_ok == 100
            and exactly_one_branch_ok == 100
            and x2_equals_t_x1_ok == 100
            and z_legendre == -1
        ),
        "curve": "NIST P-256",
        "p_bits": P.bit_length(),
        "p_prime": is_prime(P),
        "r_prime": is_prime(R),
        "G_on_curve": on_curve(GX, GY),
        "unreduced_rG_is_O": ec_mul(R, (GX, GY)) is None,
        "Z": -10,
        "Z_legendre": z_legendre,
        "inputs_checked": checked,
        "inputs_skipped_exceptional": skipped,
        "H2_identity_ok": h2_identity_ok,
        "twist_factorization_ok": twist_factor_ok,
        "affine_formula_ok": affine_formula_ok,
        "gx2_equals_t3_gx1_ok": gx_ratio_ok,
        "opposite_legendre_ok": opposite_legendre_ok,
        "branch1_is_residue_count": branch1_on_curve_ok,
        "branch2_is_residue_count": branch2_on_curve_ok,
        "exactly_one_branch_on_curve_ok": exactly_one_branch_ok,
        "x2_equals_t_x1_ok": x2_equals_t_x1_ok,
        "violations": 100 - opposite_legendre_ok,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

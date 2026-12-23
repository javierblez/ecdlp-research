#!/usr/bin/env python3
"""T-7425 verifier: RFC 7748 Curve25519 x-only Montgomery ladder and a24 identity.

Pure Python stdlib only. Checks:
  1. The projective a24 doubling identity on concrete Curve25519 integers
     (and on random ring elements).
  2. Official RFC 7748 Section 5.2 X25519 test vectors (basepoint u=9,
     scalar clamping, two direct vectors, one-iteration and 1,000-iteration
     chained vectors).
  3. 50 random clamped scalar multiplications against a full affine
     Montgomery-curve implementation y^2 = x^3 + A x^2 + x.
"""

import json
import random
import sys

P = 2**255 - 19
A = 486662
A24 = (A + 2) // 4  # 121666, task convention Z2 = E*((X-Z)^2 + a24*E)
assert A24 == 121666


def inv(x, p=P):
    return pow(x % p, p - 2, p)


def sqrt_mod(x, p=P):
    """Square root mod p for p = 2^255-19 (p % 8 == 5), returns None if non-residue."""
    x %= p
    if x == 0:
        return 0
    if pow(x, (p - 1) // 2, p) != 1:
        return None
    # p = 5 mod 8: r = x^((p+3)/8); fix up with sqrt(-1) = 2^((p-1)/4).
    r = pow(x, (p + 3) // 8, p)
    if (r * r - x) % p != 0:
        r = (r * pow(2, (p - 1) // 4, p)) % p
    assert (r * r - x) % p == 0
    return r


def clamp_scalar(k_bytes):
    k = bytearray(k_bytes)
    k[0] &= 248
    k[31] &= 127
    k[31] |= 64
    return bytes(k)


def ladder_xonly(k_int, u_int, p=P, a24=A24):
    """Complete x-only Montgomery ladder (RFC 7748 style) for 255-bit scalars."""
    x1 = u_int % p
    x2, z2 = 1, 0
    x3, z3 = x1, 1
    swap = 0
    for t in range(254, -1, -1):
        kt = (k_int >> t) & 1
        swap ^= kt
        if swap:
            x2, x3 = x3, x2
            z2, z3 = z3, z2
        swap = kt
        a_lin = (x2 + z2) % p
        aa = (a_lin * a_lin) % p
        b_lin = (x2 - z2) % p
        bb = (b_lin * b_lin) % p
        e = (aa - bb) % p
        c = (x3 + z3) % p
        d = (x3 - z3) % p
        da = (d * a_lin) % p
        cb = (c * b_lin) % p
        x3 = (da + cb) % p
        x3 = (x3 * x3) % p
        z3 = (da - cb) % p
        z3 = (x1 * z3 * z3) % p
        x2 = (aa * bb) % p
        z2 = (e * ((bb + a24 * e) % p)) % p
    if swap:
        x2, x3 = x3, x2
        z2, z3 = z3, z2
    return (x2 * inv(z2, p)) % p


def x25519(k_bytes, u_bytes):
    k = int.from_bytes(clamp_scalar(k_bytes), "little")
    # RFC 7748 Section 5: X25519 masks the most significant bit of u.
    ub = bytearray(u_bytes)
    ub[31] &= 127
    u = int.from_bytes(ub, "little")
    return ladder_xonly(k, u).to_bytes(32, "little")


# ---------- affine Montgomery arithmetic on y^2 = x^3 + A x^2 + x ----------

def affine_double(pt, p=P, A=A):
    if pt is None:
        return None
    x, y = pt
    if y % p == 0:
        return None
    lam = ((3 * x * x + 2 * A * x + 1) * inv(2 * y, p)) % p
    x3 = (lam * lam - A - 2 * x) % p
    y3 = (lam * (x - x3) - y) % p
    return (x3, y3)


def affine_add(p1, p2, p=P, A=A):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        return affine_double(p1, p, A)
    lam = ((y2 - y1) * inv(x2 - x1, p)) % p
    x3 = (lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def affine_mul(k, pt, p=P, A=A):
    res = None
    base = pt
    while k > 0:
        if k & 1:
            res = affine_add(res, base, p, A)
        base = affine_double(base, p, A)
        k >>= 1
    return res


def on_curve(pt, p=P, A=A):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x * x + x)) % p == 0


def main():
    report = {}

    # 1. a24 projective doubling identity: E*((X-Z)^2 + a24*E) = 4*X*Z*(X^2+A*X*Z+Z^2)
    rng = random.Random(7425)
    ident_ok = True
    for _ in range(200):
        X = rng.randrange(P)
        Z = rng.randrange(P)
        E = ((X + Z) ** 2 - (X - Z) ** 2) % P
        lhs = (E * ((X - Z) ** 2 + A24 * E)) % P
        rhs = (4 * X * Z * (X * X + A * X * Z + Z * Z)) % P
        if lhs != rhs:
            ident_ok = False
            break
    report["a24_identity_random_200"] = ident_ok

    # Explicit scalar-clamping bit-rule check (RFC 7748 Section 5).
    clamp_ok = True
    for _ in range(100):
        kb = bytes(rng.randrange(256) for _ in range(32))
        kc = clamp_scalar(kb)
        if (kc[0] & 7) != 0 or (kc[31] & 128) != 0 or (kc[31] & 64) != 64:
            clamp_ok = False
            break
    report["scalar_clamping_rules"] = clamp_ok

    # 2. RFC 7748 Section 5.2 test vectors
    vectors = [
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
    direct_ok = True
    for k_hex, u_hex, expected_hex in vectors:
        got = x25519(bytes.fromhex(k_hex), bytes.fromhex(u_hex)).hex()
        if got != expected_hex:
            direct_ok = False
            print("vector mismatch", got, expected_hex, file=sys.stderr)
    report["rfc7748_direct_vectors"] = direct_ok

    # RFC 7748 basepoint test: X25519(9, 9) with clamped scalar 9
    base = bytes([9] + [0] * 31)
    got_base = x25519(base, base).hex()
    expected_base = "422c8e7a6227d7bca1350b3e2bb7279f7897b87bb6854b783c60e80311ae3079"
    report["rfc7748_basepoint_one_iteration"] = (got_base == expected_base)
    if got_base != expected_base:
        print("base mismatch", got_base, expected_base, file=sys.stderr)

    # 1,000-iteration chained test
    k = base
    u = base
    for _ in range(1000):
        k, u = x25519(k, u), k
    got_1000 = k.hex()
    expected_1000 = "684cf59ba83309552800ef566f2f4d3c1c3887c49360e3875f2eb94d99532c51"
    report["rfc7748_1000_iterations"] = (got_1000 == expected_1000)
    if got_1000 != expected_1000:
        print("1000 mismatch", got_1000, expected_1000, file=sys.stderr)

    # 3. 50 random clamped scalar multiplications vs affine Montgomery arithmetic
    # Curve25519 basepoint u=9, y^2 = 9^3 + A*9^2 + 9.
    u0 = 9
    y0 = sqrt_mod(u0**3 + A * u0**2 + u0)
    assert y0 is not None and on_curve((u0, y0))
    affine_ok = 0
    trials = 50
    for i in range(trials):
        kb = bytes(rng.randrange(256) for _ in range(32))
        kc = clamp_scalar(kb)
        k_int = int.from_bytes(kc, "little")
        ladder_x = ladder_xonly(k_int, u0)
        affine_pt = affine_mul(k_int, (u0, y0))
        assert on_curve(affine_pt)
        affine_x = None if affine_pt is None else affine_pt[0]
        if ladder_x == affine_x:
            affine_ok += 1
        else:
            print("affine mismatch at trial", i, file=sys.stderr)
    report["random_affine_matches"] = affine_ok
    report["random_affine_trials"] = trials
    report["ok"] = bool(
        ident_ok
        and clamp_ok
        and direct_ok
        and report["rfc7748_basepoint_one_iteration"]
        and report["rfc7748_1000_iterations"]
        and affine_ok == trials
    )
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()

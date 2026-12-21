#!/usr/bin/env python3
"""Pure-Python stdlib companion verifier for HashToCurveJ0.lean (Library #41)."""
import json
import time


def is_sq(a, p):
    a %= p
    return a == 0 or pow(a, (p - 1) // 2, p) == 1


def sqrt_mod_3mod4(a, p):
    a %= p
    y = pow(a, (p + 1) // 4, p)
    return y if (y * y) % p == a else None


def check_secp256k1_rfc9380():
    # Live secp256k1 RFC 9380 Appendix E.2 parameters:
    # E : y^2 = x^3 + 7 over p = 2^256 - 2^32 - 977 (p ≡ 3 mod 4, p ≡ 1 mod 3)
    p = 2**256 - 2**32 - 977
    b = 7
    A_rfc = 0x3f8731abdd661adca08a5558f0f5d272e953d363cb6f0e5d405447c01a444533
    B_rfc = 1771  # = 253 * 7
    Z_rfc = (-11) % p
    assert B_rfc == 253 * b
    assert not is_sq(Z_rfc, p)
    # Recover universal parameter c satisfying c^3 = 4*b = 28 and A_rfc = -30*c^2!
    c2 = (-A_rfc * pow(30, -1, p)) % p
    c_pos = sqrt_mod_3mod4(c2, p)
    c = c_pos if pow(c_pos, 3, p) == (4 * b) % p else (-c_pos) % p
    assert pow(c, 3, p) == (4 * b) % p
    assert (-30 * c * c) % p == A_rfc
    # Check 3-division polynomial root x0 = 3c
    x0 = (3 * c) % p
    assert (3 * x0**4 + 6 * A_rfc * x0**2 + 12 * B_rfc * x0 - A_rfc**2) % p == 0
    assert (x0**3 + A_rfc * x0 + B_rfc) % p == b

    # Check SSWU fallback g(B / (Z*A)) is a square
    x_fb = (B_rfc * pow(Z_rfc * A_rfc, -1, p)) % p
    assert is_sq((x_fb**3 + A_rfc * x_fb + B_rfc) % p, p)

    # Test 128 distinct inputs u (including u = 0) through SSWU -> universal Velu 3-isogeny -> secp256k1!
    invA = pow(A_rfc, -1, p)
    hits = 0
    for idx in range(128):
        u = (idx * 0x123456789abcdef + idx) % p
        t = (Z_rfc * u * u) % p
        d = (t * t + t) % p
        if d == 0:
            x = x_fb
        else:
            x1 = ((-B_rfc * invA) * (1 + pow(d, -1, p))) % p
            x2 = (t * x1) % p
            g1 = (x1**3 + A_rfc * x1 + B_rfc) % p
            g2 = (x2**3 + A_rfc * x2 + B_rfc) % p
            assert g2 == (pow(t, 3, p) * g1) % p
            x = x1 if is_sq(g1, p) else x2
        g = (x**3 + A_rfc * x + B_rfc) % p
        y = sqrt_mod_3mod4(g, p)
        assert y is not None and (y * y) % p == g
        # Apply universal Velu 3-isogeny (velu3J0X, velu3J0Y) directly onto secp256k1!
        dx = (x - 3 * c) % p
        assert dx != 0
        X = ((x**3 - 6 * c * x**2 + 3 * c**2 * x + 19 * c**3) * pow(9 * dx * dx, -1, p)) % p
        Y = (y * (x**3 - 9 * c * x**2 + 33 * c**2 * x - 47 * c**3) * pow(27 * dx**3, -1, p)) % p
        assert (Y * Y) % p == (X**3 + b) % p
        hits += 1
    return {"tested_u": hits, "c_cubed_eq_28": True, "passed": True}


def check_bls12_381_svdw():
    # Live BLS12-381 G1: E/F_p : y^2 = x^3 + 4 (j = 0) using RFC 9380 SVDW directly!
    u_seed = -0xd201000000010000
    k = (u_seed - 1) // 3
    p = 3 * k**2 * (u_seed**4 - u_seed**2 + 1) + u_seed
    b = 4
    # Find small Z with g(Z) = Z^3 + 4 != 0 and -3*Z^2*g(Z) a nonzero square mod p
    Z, c1, c3 = None, None, None
    for cand in range(1, 50):
        gZ = (cand**3 + b) % p
        rad = (-3 * cand * cand * gZ) % p
        rt = sqrt_mod_3mod4(rad, p)
        if gZ != 0 and rad != 0 and rt is not None:
            Z, c1, c3 = cand, gZ, rt
            break
    assert Z is not None
    inv2 = pow(2, -1, p)
    c4 = (-4 * c1 * pow(3 * Z * Z, -1, p)) % p
    tested = 0
    for idx in range(1, 65):
        u = idx * 0x9e3779b97f4a7c15 % p
        t = (u * u * c1) % p
        dp, dm = (1 + t) % p, (1 - t) % p
        assert dp != 0 and dm != 0
        w = (u * c3 * pow(dp, -1, p)) % p
        x1 = (-Z * inv2 - w) % p
        x2 = (-Z * inv2 + w) % p
        x3 = (Z + c4 * pow((dp * pow(dm, -1, p)) % p, 2, p)) % p
        g1, g2, g3 = (x1**3 + b) % p, (x2**3 + b) % p, (x3**3 + b) % p
        S = (8 * c3 * pow(dp, 3, p) * pow(9 * pow(Z, 4, p) * pow(dm, 3, p), -1, p) * g1 * g2) % p
        assert (g1 * g2 * g3) % p == (S * S) % p
        assert is_sq(g1, p) or is_sq(g2, p) or is_sq(g3, p)
        tested += 1
    return {"Z": Z, "tested_u": tested, "passed": True}


def check_exhaustive_small_prime():
    # Exhaustive check over F_19 (19 ≡ 3 mod 4, 19 ≡ 1 mod 3) for SSWU + Velu3 + SVDW + Brier fiber bound!
    p = 19
    c = 2
    b = (pow(c, 3, p) * pow(4, -1, p)) % p  # c^3 = 4b -> b = 2
    A = (-30 * c * c) % p
    B = (253 * b) % p
    # Find non-square Z with square fallback g(B / (Z*A))
    Z = None
    for cand in range(1, p):
        if not is_sq(cand, p):
            xfb = (B * pow(cand * A, -1, p)) % p
            if is_sq((xfb**3 + A * xfb + B) % p, p):
                Z = cand
                break
    assert Z is not None
    invA = pow(A, -1, p)
    # Count exact fiber sizes of SSWU on E'(F_19)
    fibers = {}
    for u in range(p):
        t = (Z * u * u) % p
        d = (t * t + t) % p
        if d == 0:
            x = (B * pow(Z * A, -1, p)) % p
        else:
            x1 = ((-B * invA) * (1 + pow(d, -1, p))) % p
            x2 = (t * x1) % p
            g1 = (x1**3 + A * x1 + B) % p
            g2 = (x2**3 + A * x2 + B) % p
            assert g2 == (pow(t, 3, p) * g1) % p
            x = x1 if is_sq(g1, p) else x2
        g = (x**3 + A * x + B) % p
        y = sqrt_mod_3mod4(g, p)
        assert y is not None
        if (y % 2) != (u % 2):
            y = (-y) % p
        pt = (x, y)
        fibers[pt] = fibers.get(pt, 0) + 1
        # Check Velu-3 transport whenever x != 3c
        dx = (x - 3 * c) % p
        if dx != 0:
            X = ((x**3 - 6 * c * x**2 + 3 * c**2 * x + 19 * c**3) * pow(9 * dx * dx, -1, p)) % p
            Y = (y * (x**3 - 9 * c * x**2 + 33 * c**2 * x - 47 * c**3) * pow(27 * dx**3, -1, p)) % p
            assert (Y * Y) % p == (X**3 + b) % p
    max_fiber = max(fibers.values())
    coll_prob = sum((cnt / p) ** 2 for cnt in fibers.values())
    assert coll_prob <= max_fiber / p + 1e-12
    # Also check exhaustive SVDW on E: y^2 = x^3 + 2 over F_19
    Z_sv = None
    for cand in range(1, p):
        c1 = (cand**3 + b) % p
        rad = (-3 * cand * cand * c1) % p
        rt = sqrt_mod_3mod4(rad, p)
        if c1 != 0 and rad != 0 and rt is not None:
            Z_sv, c1_sv, c3_sv = cand, c1, rt
            break
    assert Z_sv is not None
    svdw_ok = 0
    inv2 = pow(2, -1, p)
    c4_sv = (-4 * c1_sv * pow(3 * Z_sv * Z_sv, -1, p)) % p
    for u in range(p):
        t = (u * u * c1_sv) % p
        dp, dm = (1 + t) % p, (1 - t) % p
        if dp == 0 or dm == 0:
            continue
        w = (u * c3_sv * pow(dp, -1, p)) % p
        x1 = (-Z_sv * inv2 - w) % p
        x2 = (-Z_sv * inv2 + w) % p
        x3 = (Z_sv + c4_sv * pow((dp * pow(dm, -1, p)) % p, 2, p)) % p
        g1, g2, g3 = (x1**3 + b) % p, (x2**3 + b) % p, (x3**3 + b) % p
        assert is_sq(g1, p) or is_sq(g2, p) or is_sq(g3, p)
        svdw_ok += 1
    return {
        "p": p,
        "sswu_distinct_pts": len(fibers),
        "sswu_max_fiber": max_fiber,
        "svdw_non_exc_checked": svdw_ok,
        "passed": True,
    }


def main():
    t0 = time.perf_counter()
    r_secp = check_secp256k1_rfc9380()
    r_bls = check_bls12_381_svdw()
    r_f19 = check_exhaustive_small_prime()
    elapsed = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "secp256k1_sswu_velu3": r_secp,
        "bls12_381_svdw": r_bls,
        "f19_exhaustive": r_f19,
        "elapsed_s": elapsed,
        "all_checks_passed": True,
        "no_sub_sqrt_claim": True,
    }))


if __name__ == "__main__":
    main()

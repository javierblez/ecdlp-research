#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-7295 (Smart-Anomalous.2, < 3 s runtime).

Verifies the non-anomalous Hasse barrier (p >= 7, t^2 <= 4*p, t != 1 => p does not
divide N = p + 1 - t) and the failure of Smart's p-adic lift ([p]P_tilde != O mod p,
so [p]P_tilde fails to enter the formal group E_1(Z/p^2 Z)) across:
  - 4 standardized curves: secp256k1, NIST P-256, BN254, and BLS12-381;
  - 20 deterministically generated non-anomalous prime-order general Weierstrass
    curves E/F_p : y^2 = x^3 + a*x + b (seed 32102).
Uses complete division-free projective addition on Y^2 Z = X^3 + a X Z^2 + b Z^3
over Z/p^2 Z. Makes no sub-sqrt(r) ECDLP claim.
"""
import json
import random
import time

SEED = 32102


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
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


def tonelli_shanks(n, p):
    """Square root of quadratic residue n mod odd prime p."""
    assert pow(n, (p - 1) // 2, p) == 1
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        cur = (t * t) % p
        while cur != 1:
            cur = (cur * cur) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add_fp(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_fp(k, P, a, p):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add_fp(R, A, a, p)
        A = ec_add_fp(A, A, a, p)
        k >>= 1
    return R


def add_proj_complete(P1, P2, a, b, mod):
    """Renes-Costello-Batina (2016) Algorithm 1 complete addition on
    Y^2 Z = X^3 + a X Z^2 + b Z^3 over Z/p^2 Z.
    """
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    b3 = (3 * b) % mod
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % mod
    u1 = (t1 - a * t4 - b3 * t2) % mod
    u2 = (t1 + a * t4 + b3 * t2) % mod
    u3 = (a * t0 + b3 * t4 - a * a * t2) % mod
    u4 = (3 * t0 + a * t2) % mod
    X3 = (t3 * u1 - t5 * u3) % mod
    Y3 = (u4 * u3 + u2 * u1) % mod
    Z3 = (t5 * u2 + t3 * u4) % mod
    return (X3, Y3, Z3)


def mul_proj_complete(k, P, a, b, mod):
    R = (0, 1, 0)
    A = P
    while k > 0:
        if k & 1:
            R = add_proj_complete(R, A, a, b, mod)
        A = add_proj_complete(A, A, a, b, mod)
        k >>= 1
    return R


def hensel_lift_general(P, a_lift, b_lift, p, mod):
    """Minimal-x Hensel lift of P = (x0, y0) in E(F_p) to E(Z/p^2 Z)."""
    x0, y0 = P
    rhs = (x0 * x0 * x0 + a_lift * x0 + b_lift) % mod
    rem = (rhs - y0 * y0) % mod
    assert rem % p == 0
    dy = ((rem // p) * pow(2 * y0, -1, p)) % p
    yl = (y0 + dy * p) % mod
    assert (yl * yl - rhs) % mod == 0
    return (x0, yl, 1)


def standard_curves():
    curves = []

    # 1. secp256k1
    p_k1 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    r_k1 = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    P_k1 = (
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    )
    curves.append(
        {
            "name": "secp256k1",
            "p": p_k1,
            "a": 0,
            "b": 7,
            "r": r_k1,
            "N": r_k1,
            "P": P_k1,
        }
    )

    # 2. NIST P-256 (secp256r1)
    p_256 = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
    r_256 = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
    b_256 = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
    P_256 = (
        0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
        0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
    )
    curves.append(
        {
            "name": "nist_p256",
            "p": p_256,
            "a": -3,
            "b": b_256,
            "r": r_256,
            "N": r_256,
            "P": P_256,
        }
    )

    # 3. BN254 (alt_bn128)
    u_bn = 4965661367192848881
    p_bn = 36 * u_bn**4 + 36 * u_bn**3 + 24 * u_bn**2 + 6 * u_bn + 1
    r_bn = 36 * u_bn**4 + 36 * u_bn**3 + 18 * u_bn**2 + 6 * u_bn + 1
    curves.append(
        {
            "name": "bn254",
            "p": p_bn,
            "a": 0,
            "b": 3,
            "r": r_bn,
            "N": r_bn,
            "P": (1, 2),
        }
    )

    # 4. BLS12-381 (standard IETF G1 prime-order subgroup generator)
    u_bls = -0xD201000000010000
    p_bls = ((u_bls - 1) ** 2 * (u_bls**4 - u_bls**2 + 1)) // 3 + u_bls
    r_bls = u_bls**4 - u_bls**2 + 1
    h_bls = ((u_bls - 1) ** 2) // 3
    N_bls = h_bls * r_bls
    P_bls = (
        0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB,
        0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1,
    )
    curves.append(
        {
            "name": "bls12_381",
            "p": p_bls,
            "a": 0,
            "b": 4,
            "r": r_bls,
            "N": N_bls,
            "P": P_bls,
        }
    )

    return curves


def count_points_small(p, a, b):
    """Exact group order #E(F_p) via quadratic-residue table for small prime p."""
    qr = [0] * p
    for y in range(1, (p + 1) // 2):
        qr[(y * y) % p] = 2
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        else:
            total += qr[rhs]
    return total


def generate_synthetic_curves(count=20):
    """Deterministically generate 20 non-anomalous prime-order curves over 11-13 bit primes."""
    rng = random.Random(SEED)
    out = []
    used = set()
    while len(out) < count:
        p = rng.randint(1024, 8191) | 1
        if not is_prime(p):
            continue
        a = rng.randint(1, p - 1)
        b = rng.randint(1, p - 1)
        if (p, a, b) in used:
            continue
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        r = count_points_small(p, a, b)
        if r == p or not is_prime(r):
            continue
        # Find deterministic generator P != O with y_P != 0
        P = None
        for x in range(1, p):
            rhs = (x * x * x + a * x + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                y = tonelli_shanks(rhs, p)
                if y > p - y:
                    y = p - y
                P = (x, y)
                break
        if P is None:
            continue
        used.add((p, a, b))
        out.append(
            {
                "name": f"synth_{len(out):02d}_p{p}",
                "p": p,
                "a": a,
                "b": b,
                "r": r,
                "N": r,
                "P": P,
            }
        )
    return out


def audit_curve(c):
    p = c["p"]
    assert p >= 7 and is_prime(p)
    r = c["r"]
    N = c["N"]
    assert is_prime(r)
    a_fp = c["a"] % p
    b_fp = c["b"] % p
    assert (4 * pow(a_fp, 3, p) + 27 * pow(b_fp, 2, p)) % p != 0

    P = c["P"]
    xP, yP = P
    assert (yP * yP - (xP * xP * xP + a_fp * xP + b_fp)) % p == 0

    # Confirm P has exact prime order r in E(F_p)
    assert ec_mul_fp(r, P, a_fp, p) is None

    # Frobenius trace t = p + 1 - N
    t = p + 1 - N
    hasse_holds = t * t <= 4 * p
    t_ne_one = t != 1
    p_ndvd_N = (N % p) != 0
    p_ndvd_r = (r % p) != 0

    # Evaluate [p]P in E(F_p)
    pP_fp = ec_mul_fp(p, P, a_fp, p)
    pP_ne_O_fp = pP_fp is not None

    # Evaluate Smart's p-adic lift [p]P_tilde in E(Z/p^2 Z)
    mod = p * p
    a_mod = c["a"] % mod
    b_mod = c["b"] % mod
    P_tilde = hensel_lift_general(P, a_mod, b_mod, p, mod)
    pP_tilde = mul_proj_complete(p, P_tilde, a_mod, b_mod, mod)
    # In projective coordinates mod p^2, entering the formal group ker(mod p) requires Z == 0 (mod p)
    not_in_formal_group = (pP_tilde[2] % p) != 0
    # Cross-check reduction of [p]P_tilde mod p matches affine [p]P in E(F_p)
    invZ_fp = pow(pP_tilde[2] % p, -1, p)
    proj_to_fp = ((pP_tilde[0] * invZ_fp) % p, (pP_tilde[1] * invZ_fp) % p)
    assert proj_to_fp == pP_fp

    assert (
        hasse_holds
        and t_ne_one
        and p_ndvd_N
        and p_ndvd_r
        and pP_ne_O_fp
        and not_in_formal_group
    )
    return {
        "name": c["name"],
        "p_bits": p.bit_length(),
        "hasse_bound": hasse_holds,
        "t_ne_1": t_ne_one,
        "p_ndvd_N": p_ndvd_N,
        "p_ndvd_r": p_ndvd_r,
        "pP_ne_O_fp": pP_ne_O_fp,
        "smart_lift_outside_formal_group": not_in_formal_group,
    }


def main():
    t0 = time.time()
    std = standard_curves()
    synth = generate_synthetic_curves(20)

    std_results = {}
    for c in std:
        res = audit_curve(c)
        std_results[c["name"]] = {
            "hasse_bound": res["hasse_bound"],
            "t_ne_1": res["t_ne_1"],
            "p_ndvd_r": res["p_ndvd_r"],
            "smart_lift_outside_formal_group": res["smart_lift_outside_formal_group"],
        }

    synth_results = [audit_curve(c) for c in synth]

    all_records = list(std_results.values()) + synth_results
    total_verified = len(all_records)
    assert total_verified == 24

    out = {
        "ok": True,
        "task": "T-7295",
        "no_sub_sqrt_claim": True,
        "standard_curves_verified": len(std_results),
        "synthetic_curves_verified": len(synth_results),
        "total_curves_verified": total_verified,
        "all_hasse_holds": all(r["hasse_bound"] for r in all_records),
        "all_t_ne_1": all(r["t_ne_1"] for r in all_records),
        "all_p_ndvd_r": all(r["p_ndvd_r"] for r in all_records),
        "all_smart_lifts_outside_formal_group": all(
            r["smart_lift_outside_formal_group"] for r in all_records
        ),
        "standard_curves": std_results,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()

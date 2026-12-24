#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8178 (ECDLP.R356.H2):
Elkies eigenvalue trace recovery t = lam + p * lam^-1 (mod ell), discriminant squareness
t^2 - 4*p = (2*lam - t)^2 (mod ell), and Elkies vs. Atkin prime classification for
all primes ell <= 97 on secp256k1 and NIST P-256.

Verifies:
1. Certifies secp256k1 and NIST P-256 (basepoint on curve, unreduced [r]G = O and [r-1]G = -G,
   exact Frobenius trace t = p + 1 - r and Hasse bound |t| <= 2*sqrt(p)).
2. Classifies all 25 primes ell <= 97 on both curves into Elkies (charpoly X^2 - t*X + p
   splits over F_ell) vs. Atkin (irreducible over F_ell):
   - On every Elkies prime ell, verifies every eigenvalue lam satisfies H2:
     t = lam + p * lam^-1 (mod ell), t^2 - 4*p = (2*lam - t)^2 (mod ell),
     and Vieta conjugate mu = p * lam^-1 satisfies mu^2 - t*mu + p = 0, lam + mu = t, lam*mu = p.
   - On every Atkin prime ell, exhaustively verifies 0 roots in F_ell and Legendre(t^2 - 4*p, ell) = -1.
   - On secp256k1 (j = 0 CM, D_CM = -3), verifies t^2 - 4*p = -3 * v^2 identically, confirming
     the CM splitting law (odd unramified ell > 3 is Elkies iff ell = 1 mod 3).
   - Verifies CRT reconstruction of t modulo the product of all Elkies primes <= 97 on both curves.
"""

import json
import math

CURVES = {
    "secp256k1": {
        "p": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
        "a": 0,
        "b": 7,
        "r": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
        "G": (
            0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
            0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
        ),
    },
    "NIST-P256": {
        "p": 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF,
        "a": 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFC,
        "b": 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B,
        "r": 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551,
        "G": (
            0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
            0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
        ),
    },
}

PRIMES_LE_97 = [
    2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
]


def on_curve(pt, a, b, p):
    x, y = pt
    return (y * y - (x * x * x + a * x + b)) % p == 0


def jac_dbl(pt, a, p):
    X1, Y1, Z1 = pt
    if Z1 == 0 or Y1 == 0:
        return (1, 1, 0)
    Z1Z1 = (Z1 * Z1) % p
    Y1Y1 = (Y1 * Y1) % p
    S = (4 * X1 * Y1Y1) % p
    M = (3 * X1 * X1 + a * Z1Z1 * Z1Z1) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * Y1Y1 * Y1Y1) % p
    Z3 = (2 * Y1 * Z1) % p
    return (X3, Y3, Z3)


def jac_add(p1, p2, a, p):
    X1, Y1, Z1 = p1
    X2, Y2, Z2 = p2
    if Z1 == 0:
        return p2
    if Z2 == 0:
        return p1
    Z1Z1 = (Z1 * Z1) % p
    Z2Z2 = (Z2 * Z2) % p
    U1 = (X1 * Z2Z2) % p
    U2 = (X2 * Z1Z1) % p
    S1 = (Y1 * Z2 % p * Z2Z2) % p
    S2 = (Y2 * Z1 % p * Z1Z1) % p
    if U1 == U2:
        if S1 == S2:
            return jac_dbl(p1, a, p)
        return (1, 1, 0)
    H = (U2 - U1) % p
    I = ((2 * H) * (2 * H)) % p
    J = (H * I) % p
    r = (2 * (S2 - S1)) % p
    V = (U1 * I) % p
    X3 = (r * r - J - 2 * V) % p
    Y3 = (r * (V - X3) - 2 * S1 * J) % p
    Z3 = (((Z1 + Z2) * (Z1 + Z2) - Z1Z1 - Z2Z2) * H) % p
    return (X3, Y3, Z3)


def jac_to_affine(pt, p):
    X, Y, Z = pt
    if Z == 0:
        return None
    invZ = pow(Z, p - 2, p)
    invZ2 = (invZ * invZ) % p
    invZ3 = (invZ2 * invZ) % p
    return ((X * invZ2) % p, (Y * invZ3) % p)


def smul_unreduced(k, pt, a, p):
    """Unreduced binary Jacobian scalar multiplication (never reduces k mod r)."""
    assert k >= 0
    acc = (1, 1, 0)
    cur = (pt[0], pt[1], 1)
    n = k
    while n > 0:
        if n & 1:
            acc = jac_add(acc, cur, a, p)
        cur = jac_dbl(cur, a, p)
        n >>= 1
    return jac_to_affine(acc, p)


def legendre_mod_ell(val, ell):
    assert ell > 2
    v = val % ell
    if v == 0:
        return 0
    r = pow(v, (ell - 1) // 2, ell)
    return 1 if r == 1 else -1


def crt_combine(congruences):
    """Combine list of (rem, mod) with pairwise coprime moduli."""
    x = 0
    M = 1
    for rem, m in congruences:
        inv = pow(M % m, m - 2, m)
        k = ((rem - x) * inv) % m
        x += M * k
        M *= m
    return x % M, M


def analyze_curve(name, cfg):
    p, a, b, r, G = cfg["p"], cfg["a"], cfg["b"], cfg["r"], cfg["G"]
    assert on_curve(G, a, b, p)
    assert smul_unreduced(r, G, a, p) is None
    assert smul_unreduced(r - 1, G, a, p) == (G[0], (-G[1]) % p)

    t = p + 1 - r
    delta = t * t - 4 * p
    assert delta < 0  # Hasse bound |t| < 2*sqrt(p)

    elkies_primes = []
    atkin_primes = []
    ramified_elkies = []
    h2_eigenvalue_checks = 0
    atkin_zero_root_checks = 0
    crt_pairs = []

    for ell in PRIMES_LE_97:
        t_mod = t % ell
        p_mod = p % ell
        delta_mod = delta % ell
        roots = [lam for lam in range(ell) if (lam * lam - t_mod * lam + p_mod) % ell == 0]

        if ell == 2:
            is_elkies = len(roots) > 0
        else:
            leg = legendre_mod_ell(delta_mod, ell)
            is_elkies = leg in (0, 1)
            assert is_elkies == (len(roots) > 0)
            if leg == 0:
                ramified_elkies.append(ell)

        if is_elkies:
            elkies_primes.append(ell)
            recovered_t = None
            for lam in roots:
                assert (lam * lam - t * lam + p) % ell == 0
                # H2 discriminant squareness
                assert ((t * t - 4 * p) - (2 * lam - t) ** 2) % ell == 0
                # Invertible eigenvalue (always true since ell <= 97 < p and p is prime, so p % ell != 0)
                assert lam != 0
                inv = pow(lam, ell - 2, ell)
                assert (lam * inv - 1) % ell == 0
                # H2 trace recovery
                t_rec = (lam + p * inv) % ell
                assert (t - (lam + p * inv)) % ell == 0
                assert t_rec == t_mod
                # Conjugate eigenvalue & Vieta relations
                mu = (p * inv) % ell
                assert (mu * mu - t * mu + p) % ell == 0
                assert (lam + mu - t) % ell == 0
                assert (lam * mu - p) % ell == 0
                recovered_t = t_rec
                h2_eigenvalue_checks += 1
            crt_pairs.append((recovered_t, ell))
        else:
            atkin_primes.append(ell)
            assert len(roots) == 0
            if ell > 2:
                assert legendre_mod_ell(delta_mod, ell) == -1
            atkin_zero_root_checks += 1

    # Verify CRT combination across all Elkies primes <= 97 matches true trace t
    t_crt, M_elkies = crt_combine(crt_pairs)
    assert t % M_elkies == t_crt

    return {
        "t": t,
        "delta": delta,
        "elkies_primes": elkies_primes,
        "atkin_primes": atkin_primes,
        "ramified_elkies": ramified_elkies,
        "h2_eigenvalue_checks": h2_eigenvalue_checks,
        "atkin_zero_root_checks": atkin_zero_root_checks,
        "crt_ok": (t % M_elkies == t_crt),
        "M_elkies_bits": M_elkies.bit_length(),
    }


def main():
    secp = analyze_curve("secp256k1", CURVES["secp256k1"])
    p256 = analyze_curve("NIST-P256", CURVES["NIST-P256"])

    # Verify secp256k1 CM discriminant structure: t^2 - 4*p = -3 * v^2
    assert (-secp["delta"]) % 3 == 0
    v_sq = (-secp["delta"]) // 3
    v = math.isqrt(v_sq)
    assert v * v == v_sq
    # Verify unramified odd primes > 3 on secp256k1 are Elkies iff ell == 1 (mod 3)
    cm_law_checks = 0
    for ell in PRIMES_LE_97:
        if ell > 3 and v % ell != 0:
            assert (ell in secp["elkies_primes"]) == (ell % 3 == 1)
            cm_law_checks += 1

    result = {
        "task_id": "T-8178",
        "theorem": "ECDLP.R356.H2",
        "primes_le_97_count": len(PRIMES_LE_97),
        "secp256k1_unreduced_order_ok": True,
        "p256_unreduced_order_ok": True,
        "secp256k1_elkies_count": len(secp["elkies_primes"]),
        "secp256k1_atkin_count": len(secp["atkin_primes"]),
        "secp256k1_elkies_primes": ",".join(map(str, secp["elkies_primes"])),
        "secp256k1_atkin_primes": ",".join(map(str, secp["atkin_primes"])),
        "secp256k1_h2_eigenvalue_checks": secp["h2_eigenvalue_checks"],
        "secp256k1_atkin_zero_root_checks": secp["atkin_zero_root_checks"],
        "secp256k1_cm_disc_neg3_sq": (v * v == v_sq),
        "secp256k1_cm_splitting_law_checks": cm_law_checks,
        "secp256k1_elkies_crt_ok": secp["crt_ok"],
        "p256_elkies_count": len(p256["elkies_primes"]),
        "p256_atkin_count": len(p256["atkin_primes"]),
        "p256_elkies_primes": ",".join(map(str, p256["elkies_primes"])),
        "p256_atkin_primes": ",".join(map(str, p256["atkin_primes"])),
        "p256_h2_eigenvalue_checks": p256["h2_eigenvalue_checks"],
        "p256_atkin_zero_root_checks": p256["atkin_zero_root_checks"],
        "p256_elkies_crt_ok": p256["crt_ok"],
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

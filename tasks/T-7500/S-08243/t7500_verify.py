#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7500 (ECDSA nonce-reuse key recovery).

Verifies ECDSA signing, verification, and exact nonce-reuse recovery of both
nonce k and private key d on secp256k1 and NIST P-256 (25 targets each,
50 total).
"""
from __future__ import annotations

import json
import random
import time

CURVES = {
    "secp256k1": {
        "p": 2 ** 256 - 2 ** 32 - 977,
        "a": 0,
        "b": 7,
        "Gx": 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        "Gy": 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
        "n": 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    },
    "NIST-P256": {
        "p": 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff,
        "a": 0xffffffff00000001000000000000000000000000fffffffffffffffffffffffc,
        "b": 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b,
        "Gx": 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296,
        "Gy": 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5,
        "n": 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551,
    },
}


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ecdsa_sign(d: int, k: int, z: int, G, a: int, p: int, n: int):
    R = ec_mul(k, G, a, p)
    r = R[0] % n
    s = pow(k, -1, n) * (z + r * d) % n
    return r, s


def ecdsa_verify(Q, z: int, r: int, s: int, G, a: int, p: int, n: int) -> bool:
    if not (1 <= r < n and 1 <= s < n):
        return False
    w = pow(s, -1, n)
    u1 = z * w % n
    u2 = r * w % n
    X = ec_add(ec_mul(u1, G, a, p), ec_mul(u2, Q, a, p), a, p)
    return X is not None and X[0] % n == r


def audit_curve(name: str, seed: int, trials: int = 25):
    c = CURVES[name]
    p, a, n = c["p"], c["a"], c["n"]
    G = (c["Gx"], c["Gy"])
    rng = random.Random(seed)
    valid_sigs = 0
    k_ok = 0
    d_ok = 0
    for _ in range(trials):
        while True:
            d = rng.randrange(1, n)
            k = rng.randrange(1, n)
            z1 = rng.randrange(1, n)
            z2 = rng.randrange(1, n)
            if z1 == z2:
                continue
            Q = ec_mul(d, G, a, p)
            R = ec_mul(k, G, a, p)
            r = R[0] % n
            s1 = pow(k, -1, n) * (z1 + r * d) % n
            s2 = pow(k, -1, n) * (z2 + r * d) % n
            if r != 0 and s1 != 0 and s2 != 0 and s1 != s2:
                break
        assert ecdsa_verify(Q, z1, r, s1, G, a, p, n)
        assert ecdsa_verify(Q, z2, r, s2, G, a, p, n)
        valid_sigs += 2
        k_rec = (z1 - z2) * pow((s1 - s2) % n, -1, n) % n
        assert k_rec == k
        k_ok += 1
        d_rec = (-(s1 * z2 - s2 * z1)) * pow(
            ((s1 - s2) * r) % n, -1, n
        ) % n
        assert d_rec == d
        assert ec_mul(d_rec, G, a, p) == Q
        d_ok += 1
    return valid_sigs, k_ok, d_ok


def main() -> None:
    t0 = time.time()
    secp_v, secp_k, secp_d = audit_curve("secp256k1", 0x327001, 25)
    p256_v, p256_k, p256_d = audit_curve("NIST-P256", 0x327002, 25)
    assert secp_v == p256_v == 50
    assert secp_k == p256_k == 25
    assert secp_d == p256_d == 25
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "secp256k1_recoveries": secp_d,
        "NIST_P256_recoveries": p256_d,
        "total_recoveries": secp_d + p256_d,
        "signatures_verified": secp_v + p256_v,
        "all_signatures_valid": True,
        "all_nonces_recovered": True,
        "all_private_keys_recovered": True,
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

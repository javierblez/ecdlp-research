#!/usr/bin/env python3
"""Verify 25/25 256-bit secp256k1 KZG cubic polynomial commitments & opening proofs in the exponent."""
import hashlib

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def ec_neg(P): return None if P is None else (P[0], (-P[1]) % p)

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P):
    k %= n
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R

def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

tau = h256("kzg-srs-tau")
srs = [ec_mul(pow(tau, j, n), G) for j in range(4)]

for i in range(25):
    a = [h256(f"kzg-a-{i}-{j}") for j in range(4)]
    z = h256(f"kzg-z-{i}")
    C = None
    for j in range(4):
        C = ec_add(C, ec_mul(a[j], srs[j]))
    fz = (a[0] + a[1] * z + a[2] * z * z + a[3] * pow(z, 3, n)) % n
    q0 = (a[1] + a[2] * z + a[3] * z * z) % n
    q1 = (a[2] + a[3] * z) % n
    q2 = a[3]
    W = ec_add(ec_add(ec_mul(q0, srs[0]), ec_mul(q1, srs[1])), ec_mul(q2, srs[2]))
    assert ec_add(C, ec_neg(ec_mul(fz, G))) == ec_mul((tau - z) % n, W)
print("PASS: 25/25 256-bit secp256k1 KZG cubic polynomial commitments & opening proofs verified")

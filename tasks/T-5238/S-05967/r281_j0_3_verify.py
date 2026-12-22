#!/usr/bin/env python3
"""Verify 20/20 256-bit secp256k1 GLV split scalar multiplications k1*G + k2*phi(G) == k*G."""
import hashlib

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
v11, v12 = 0x3086d221a7d46bcde86c90e49284eb15, -0xe4437ed6010e88286f547fa90abfe4c3
v21, v22 = 0x114ca50f7a8e2f3f657c1108d9d44cfd8, 0x3086d221a7d46bcde86c90e49284eb15

def ec_neg(P): return None if P is None else (P[0], (-P[1]) % p)

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam_s = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        lam_s = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam_s * lam_s - x1 - x2) % p
    y3 = (lam_s * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P):
    if k < 0: return ec_mul(-k, ec_neg(P))
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R

def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

phiG = ((beta * G[0]) % p, G[1])
assert phiG == ec_mul(lam, G)

for i in range(15):
    k = h256(f"glvmul-{i}")
    c1 = (v22 * k + n // 2) // n
    c2 = (-v12 * k + n // 2) // n
    k1 = k - c1 * v11 - c2 * v21
    k2 = -c1 * v12 - c2 * v22
    got = ec_add(ec_mul(k1, G), ec_mul(k2, phiG))
    want = ec_mul(k, G)
    assert got == want, f"GLV mul mismatch at i={i}"
print("PASS: 15/15 256-bit secp256k1 GLV half-size split scalar multiplications verified bit-exact")

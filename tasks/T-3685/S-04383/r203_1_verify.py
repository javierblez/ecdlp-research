#!/usr/bin/env python3
"""Self-contained verifier for R203.1: verifies EC-ElGamal decryption & additive
homomorphism on 20/20 256-bit secp256k1 message pairs."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def ec_add(U, V):
    if U is None: return V
    if V is None: return U
    x1, y1 = U; x2, y2 = V
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)

def ec_neg(U): return None if U is None else (U[0], (-U[1]) % P)

def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

G = (GX, GY)
for i in range(1, 21):
    x = (i * 0x112233445566778899AABB + 7) % N
    Y = ec_mul(x, G)
    M1 = ec_mul(i * 101 + 3, G)
    M2 = ec_mul(i * 211 + 5, G)
    k1 = (i * 0xABCDEF123456 + 11) % N
    k2 = (i * 0x654321FEDCBA + 17) % N
    C1 = (ec_mul(k1, G), ec_add(M1, ec_mul(k1, Y)))
    C2 = (ec_mul(k2, G), ec_add(M2, ec_mul(k2, Y)))
    Csum = (ec_add(C1[0], C2[0]), ec_add(C1[1], C2[1]))
    dec = ec_add(Csum[1], ec_neg(ec_mul(x, Csum[0])))
    assert dec == ec_add(M1, M2)

print("PASS: EC-ElGamal decryption & additive homomorphism verified on 20/20 256-bit secp256k1 pairs.")

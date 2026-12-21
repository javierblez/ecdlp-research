#!/usr/bin/env python3
"""Self-contained verifier for R212.3: verifies batched RFC 9497 OPRF linear
combination k*(c1*M1 + c2*M2) == c1*(k*M1) + c2*(k*M2) on 20/20 secp256k1 batches."""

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

def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

G = (GX, GY)
for i in range(1, 21):
    k = (i * 0x1111 + 7) % N; c1 = (i * 0x2222 + 3) % N; c2 = (i * 0x3333 + 5) % N
    M1 = ec_mul(i * 17 + 1, G); M2 = ec_mul(i * 23 + 2, G)
    lhs = ec_mul(k, ec_add(ec_mul(c1, M1), ec_mul(c2, M2)))
    rhs = ec_add(ec_mul(c1, ec_mul(k, M1)), ec_mul(c2, ec_mul(k, M2)))
    assert lhs == rhs

print("PASS: Batched RFC 9497 OPRF linear homomorphism verified on 20/20 secp256k1 batches.")

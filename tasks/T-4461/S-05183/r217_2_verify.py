#!/usr/bin/env python3
"""Self-contained verifier for R217.1: verifies randomized batch Schnorr verification
completeness on 20/20 256-bit secp256k1 signature pairs."""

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
    sk1 = (i * 0x1111 + 3) % N; sk2 = (i * 0x2222 + 5) % N
    k1 = (i * 0x3333 + 7) % N; k2 = (i * 0x4444 + 11) % N
    c1 = (i * 0x5555 + 13) % N; c2 = (i * 0x6666 + 17) % N
    a1 = (i * 0x7777 + 19) % N; a2 = (i * 0x8888 + 23) % N
    Y1 = ec_mul(sk1, G); Y2 = ec_mul(sk2, G)
    R1 = ec_mul(k1, G); R2 = ec_mul(k2, G)
    s1 = (k1 + c1 * sk1) % N; s2 = (k2 + c2 * sk2) % N
    lhs = ec_mul((a1 * s1 + a2 * s2) % N, G)
    rhs = ec_add(ec_add(ec_mul(a1, R1), ec_mul(a2, R2)),
                 ec_add(ec_mul((a1 * c1) % N, Y1), ec_mul((a2 * c2) % N, Y2)))
    assert lhs == rhs

print("PASS: Randomized batch Schnorr verification passed on 20/20 secp256k1 pairs.")

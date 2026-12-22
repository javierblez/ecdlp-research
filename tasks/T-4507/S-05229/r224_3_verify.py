#!/usr/bin/env python3
"""Self-contained verifier for R224: verifies Bulletproofs IPA scalar & commitment
folding on 20/20 256-bit secp256k1 instances."""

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

G1 = (GX, GY)
G2 = ec_mul(5, G1)
for i in range(1, 21):
    a1 = (i * 11 + 3) % N; a2 = (i * 13 + 5) % N
    b1 = (i * 17 + 7) % N; b2 = (i * 19 + 11) % N
    u = (i * 23 + 13) % N; v = pow(u, -1, N)
    assert ((u*a1 + v*a2) * (v*b1 + u*b2)) % N == (u*u*a1*b2 + a1*b1 + a2*b2 + v*v*a2*b1) % N
    C_fold = ec_mul((u*a1 + v*a2) % N, ec_add(ec_mul(v, G1), ec_mul(u, G2)))
    P_comm = ec_add(ec_mul(a1, G1), ec_mul(a2, G2))
    L_comm = ec_mul(a1, G2); R_comm = ec_mul(a2, G1)
    assert C_fold == ec_add(ec_add(ec_mul((u*u)%N, L_comm), P_comm), ec_mul((v*v)%N, R_comm))

print("PASS: Bulletproofs IPA scalar & commitment folding verified on 20/20 secp256k1 instances.")

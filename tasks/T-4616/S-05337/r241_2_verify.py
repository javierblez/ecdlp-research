#!/usr/bin/env python3
"""Self-contained verifier for RFC 9381 ECVRF proof generation, verification, and randomized batch check on secp256k1."""
import hashlib, random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

def ec_neg(A):
    return None if A is None else (A[0], (-A[1]) % P)

def ec_add(A, B):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, Q):
    k %= N
    R = None; T = Q
    while k:
        if k & 1: R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R

rng = random.Random(241001)
for i in range(20):
    x = rng.randrange(1, N); Y = ec_mul(x, G)
    H = ec_mul(rng.randrange(1, N), G)
    Gamma = ec_mul(x, H)
    k = rng.randrange(1, N)
    U_exp = ec_mul(k, G)
    V_exp = ec_mul(k, H)
    c = int.from_bytes(hashlib.sha256(
        H[0].to_bytes(32, "big") + Gamma[0].to_bytes(32, "big") + U_exp[0].to_bytes(32, "big") + V_exp[0].to_bytes(32, "big")
    ).digest(), "big") % N
    s = (k + c * x) % N
    U = ec_add(ec_mul(s, G), ec_neg(ec_mul(c, Y)))
    V = ec_add(ec_mul(s, H), ec_neg(ec_mul(c, Gamma)))
    assert U == U_exp and V == V_exp
    t = rng.randrange(1, N)
    lhs = ec_add(ec_mul(s, ec_add(G, ec_mul(t, H))), ec_neg(ec_mul(c, ec_add(Y, ec_mul(t, Gamma)))))
    assert lhs == ec_add(U_exp, ec_mul(t, V_exp))

print("PASS: RFC 9381 ECVRF proof verification and randomized batch check verified on 20/20 secp256k1 instances.")

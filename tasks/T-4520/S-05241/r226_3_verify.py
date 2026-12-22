#!/usr/bin/env python3
"""Self-contained verifier for dual-key ECDH stealth address derivation & spending key recovery on secp256k1."""
import hashlib, random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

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

rng = random.Random(226001)
for i in range(20):
    a = rng.randrange(1, N)  # view secret
    b = rng.randrange(1, N)  # spend secret
    A = ec_mul(a, G)
    B = ec_mul(b, G)
    r = rng.randrange(1, N)  # ephemeral sender secret
    R_pub = ec_mul(r, G)
    S_sender = ec_mul(r, A)
    S_recip = ec_mul(a, R_pub)
    assert S_sender == S_recip, f"ECDH mismatch on trial {i}"
    c = int.from_bytes(hashlib.sha256(S_sender[0].to_bytes(32, "big") + S_sender[1].to_bytes(32, "big")).digest(), "big") % N
    P_stealth = ec_add(ec_mul(c, G), B)
    x_spend = (c + b) % N
    assert ec_mul(x_spend, G) == P_stealth, f"Stealth key mismatch on trial {i}"

print("PASS: Dual-key ECDH stealth address derivation and spend-key recovery verified on 20/20 secp256k1 instances.")

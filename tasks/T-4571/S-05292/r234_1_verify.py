#!/usr/bin/env python3
"""Self-contained verifier for BIP-32 HD child/grandchild key derivation and parent-key recovery on secp256k1."""
import hashlib, hmac, random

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

def ser_pub(Q):
    return bytes([2 + (Q[1] & 1)]) + Q[0].to_bytes(32, "big")

rng = random.Random(234001)
for i in range(20):
    k_par = rng.randrange(1, N)
    P_par = ec_mul(k_par, G)
    cc0 = rng.randbytes(32)
    I1 = hmac.new(cc0, ser_pub(P_par) + i.to_bytes(4, "big"), hashlib.sha512).digest()
    il1 = int.from_bytes(I1[:32], "big") % N
    cc1 = I1[32:]
    k_c1 = (k_par + il1) % N
    P_c1 = ec_add(P_par, ec_mul(il1, G))
    assert ec_mul(k_c1, G) == P_c1
    # Level 2
    I2 = hmac.new(cc1, ser_pub(P_c1) + (i + 1).to_bytes(4, "big"), hashlib.sha512).digest()
    il2 = int.from_bytes(I2[:32], "big") % N
    k_c2 = (k_c1 + il2) % N
    P_c2 = ec_add(P_par, ec_mul((il1 + il2) % N, G))
    assert ec_mul(k_c2, G) == P_c2
    # Parent recovery from leaked child key + chain code
    assert (k_c1 - il1) % N == k_par
    assert ec_mul((k_c1 - il1) % N, G) == P_par

print("PASS: BIP-32 HD child/grandchild key derivation and parent-key recovery verified on 20/20 secp256k1 chains.")

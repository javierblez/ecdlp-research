#!/usr/bin/env python3
"""Self-contained verifier for AOS 2-member elliptic-curve ring signatures on secp256k1."""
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

def H_chal(msg, R_pt):
    h = hashlib.sha256(msg + R_pt[0].to_bytes(32, "big") + R_pt[1].to_bytes(32, "big")).digest()
    return int.from_bytes(h, "big") % N

rng = random.Random(225001)
for i in range(20):
    x0 = rng.randrange(1, N)
    x1 = rng.randrange(1, N)
    P0 = ec_mul(x0, G)
    P1 = ec_mul(x1, G)
    msg = f"aos-ring-msg-{i}".encode()
    # Real signer is index 0
    k = rng.randrange(1, N)
    R0 = ec_mul(k, G)
    c1 = H_chal(msg, R0)
    s1 = rng.randrange(1, N)
    R1 = ec_add(ec_mul(s1, G), ec_mul(c1, P1))
    c0 = H_chal(msg, R1)
    s0 = (k - c0 * x0) % N
    # Verify ring closure
    V0 = ec_add(ec_mul(s0, G), ec_mul(c0, P0))
    assert V0 == R0, f"Ring close failed on trial {i}"
    c1_chk = H_chal(msg, V0)
    V1 = ec_add(ec_mul(s1, G), ec_mul(c1_chk, P1))
    assert V1 == R1 and H_chal(msg, V1) == c0
    # Verify rewind extraction with distinct challenge c0_alt
    c0_alt = (c0 + rng.randrange(1, N - 1)) % N
    s0_alt = (k - c0_alt * x0) % N
    x_rec = (s0 - s0_alt) * pow((c0_alt - c0) % N, -1, N) % N
    assert x_rec == x0, f"Key extraction failed on trial {i}"
    # Verify batch commitment aggregation
    lhs = ec_add(V0, V1)
    rhs = ec_add(ec_mul((s0 + s1) % N, G), ec_add(ec_mul(c0, P0), ec_mul(c1, P1)))
    assert lhs == rhs

print("PASS: AOS 2-member ring signature closure, rewind extraction, and batch sum verified on 20/20 secp256k1 instances.")

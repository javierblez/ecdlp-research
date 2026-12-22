#!/usr/bin/env python3
"""Self-contained verifier for NAF signed-digit encoding, non-adjacency, and scalar multiplication on secp256k1."""
import random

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

def ec_mul_bin(k, Q):
    R = None; T = Q
    while k:
        if k & 1: R = ec_add(R, T)
        T = ec_add(T, T)
        k >>= 1
    return R

def to_naf(k):
    digits = []
    while k > 0:
        if k & 1:
            d = 2 - (k % 4)
            k -= d
        else:
            d = 0
        digits.append(d)
        k >>= 1
    return digits

def ec_mul_naf(k, Q):
    digits = to_naf(k)
    nQ = ec_neg(Q)
    R = None
    for d in reversed(digits):
        R = ec_add(R, R)
        if d == 1: R = ec_add(R, Q)
        elif d == -1: R = ec_add(R, nQ)
    return R, digits

rng = random.Random(221001)
total_bits = 0
total_nz = 0
for i in range(20):
    k = rng.randrange(1, N)
    pt_naf, digits = ec_mul_naf(k, G)
    pt_bin = ec_mul_bin(k, G)
    assert pt_naf == pt_bin
    # Verify exact reconstruction & non-adjacency
    val = sum(d << idx for idx, d in enumerate(digits))
    assert val == k
    for j in range(len(digits) - 1):
        assert digits[j] * digits[j + 1] == 0
    total_bits += len(digits)
    total_nz += sum(1 for d in digits if d != 0)

density = total_nz / total_bits
assert 0.28 < density < 0.38
print(f"PASS: NAF signed-digit encoding, non-adjacency, and secp256k1 scalar-mul verified on 20/20 256-bit scalars (density={density:.4f} ~ 1/3).")

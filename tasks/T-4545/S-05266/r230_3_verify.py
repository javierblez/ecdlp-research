#!/usr/bin/env python3
"""Self-contained verifier for Pedersen commitment homomorphism, binding-to-DLP reduction, and batch opening on secp256k1."""
import random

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

rng = random.Random(230001)
for i in range(20):
    alpha = rng.randrange(1, N)
    H = ec_mul(alpha, G)
    m1, r1 = rng.randrange(1, N), rng.randrange(1, N)
    m2, r2 = rng.randrange(1, N), rng.randrange(1, N)
    C1 = ec_add(ec_mul(m1, G), ec_mul(r1, H))
    C2 = ec_add(ec_mul(m2, G), ec_mul(r2, H))
    # 1. Homomorphic addition
    assert ec_add(C1, C2) == ec_add(ec_mul((m1 + m2) % N, G), ec_mul((r1 + r2) % N, H))
    # 2. Binding-to-DLP: equivocate C1 using trapdoor alpha
    r1_alt = (r1 + rng.randrange(1, N - 1)) % N
    m1_alt = (m1 + (r1 - r1_alt) * alpha) % N
    assert ec_add(ec_mul(m1_alt, G), ec_mul(r1_alt, H)) == C1
    alpha_rec = ((m1 - m1_alt) * pow((r1_alt - r1) % N, -1, N)) % N
    assert alpha_rec == alpha
    # 3. Randomized batch opening
    t = rng.randrange(1, N)
    assert ec_add(ec_mul(t, C1), C2) == ec_add(ec_mul((t * m1 + m2) % N, G), ec_mul((t * r1 + r2) % N, H))

print("PASS: Pedersen commitment homomorphism, binding-to-DLP extraction, and batch opening verified on 20/20 secp256k1 instances.")

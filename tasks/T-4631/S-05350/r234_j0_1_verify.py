#!/usr/bin/env python3
"""Self-contained verifier for short Weierstrass discriminant specialization (j=0, j=1728) and u^12 isomorphism scaling."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

def disc(a, b):
    return (-16 * (4 * pow(a, 3, P) + 27 * b * b)) % P

def j_inv(a, b):
    denom = (4 * pow(a, 3, P) + 27 * b * b) % P
    return (1728 * 4 * pow(a, 3, P) * pow(denom, -1, P)) % P

rng = random.Random(234101)
for i in range(20):
    a = rng.randrange(1, P)
    b = rng.randrange(1, P)
    u = rng.randrange(1, P)
    # 1. j=0 specialization (a=0, e.g. secp256k1 b=7)
    assert disc(0, b) == (-432 * b * b) % P and j_inv(0, b) == 0
    # 2. j=1728 specialization (b=0)
    assert disc(a, 0) == (-64 * pow(a, 3, P)) % P and j_inv(a, 0) == 1728
    # 3. Isomorphism scaling (a', b') = (u^4*a, u^6*b) scales disc by u^12 and preserves j-invariant
    ap = (pow(u, 4, P) * a) % P
    bp = (pow(u, 6, P) * b) % P
    assert disc(ap, bp) == (pow(u, 12, P) * disc(a, b)) % P
    if (4 * pow(a, 3, P) + 27 * b * b) % P != 0:
        assert j_inv(ap, bp) == j_inv(a, b)

print("PASS: Short Weierstrass discriminant (j=0, j=1728) and u^12 isomorphism scaling / j-invariance verified on 20/20 curves.")

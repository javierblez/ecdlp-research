#!/usr/bin/env python3
"""Self-contained verifier for R255.2: Pippenger triangular running-sum bucket accumulation on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def ec_add(p1, p2):
    if p1 is None: return p2
    if p2 is None: return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, pt):
    res = None
    addend = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return res

def main():
    rng = random.Random(202604332)
    G = (Gx, Gy)
    for _ in range(30):
        B1 = ec_mul(rng.randrange(1, 1 << 20), G)
        B2 = ec_mul(rng.randrange(1, 1 << 20), G)
        B3 = ec_mul(rng.randrange(1, 1 << 20), G)
        S3 = B3
        S2 = ec_add(S3, B2)
        S1 = ec_add(S2, B1)
        lhs = ec_add(ec_add(S1, S2), S3)
        rhs = ec_add(ec_add(B1, ec_mul(2, B2)), ec_mul(3, B3))
        assert lhs == rhs
    print("TRIANGULAR_BUCKET_CHECKS=30/30")
    print("PASS: R255.2 triangular running-sum bucket accumulation verified on secp256k1.")

if __name__ == "__main__":
    main()

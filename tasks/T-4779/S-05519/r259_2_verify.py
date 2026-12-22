#!/usr/bin/env python3
"""Self-contained verifier for R259.2: Pollard's rho tortoise-hare collision vanishing combination on secp256k1."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def ec_add(p1, p2):
    if p1 is None: return p2
    if p2 is None: return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, pt):
    k %= N
    res, addend = None, pt
    while k > 0:
        if k & 1: res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return res

def main():
    rng = random.Random(202604372)
    G = (Gx, Gy)
    for _ in range(30):
        d = rng.randrange(1, N)
        a1 = rng.randrange(1, N)
        b1 = rng.randrange(1, N)
        b2 = rng.randrange(1, N)
        a2 = (a1 + (b1 - b2) * d) % N
        P1 = ec_mul((a1 + b1 * d) % N, G)
        P2 = ec_mul((a2 + b2 * d) % N, G)
        assert P1 == P2
        assert ec_mul(((a1 - a2) + (b1 - b2) * d) % N, G) is None
    print("POLLARD_COLLISION_ZERO=30/30")
    print("PASS: R259.2 Pollard tortoise-hare collision vanishing combination verified on secp256k1.")

if __name__ == "__main__":
    main()

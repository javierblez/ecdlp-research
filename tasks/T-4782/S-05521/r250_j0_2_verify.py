#!/usr/bin/env python3
"""Self-contained verifier for R250_j0.2: exact secp256k1 GLV Shamir double-scalar group identity k1*P + k2*phi(P) = k*P."""
import random

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
A1 = 0x3086D221A7D46BCDE86C90E49284EB15
B1 = -0xE4437ED6010E88286F547FA90ABFE4C3
A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
B2 = 0x3086D221A7D46BCDE86C90E49284EB15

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

def ec_neg(pt): return None if pt is None else (pt[0], (-pt[1]) % P)

def ec_mul(k, pt):
    if k < 0:
        return ec_mul(-k, ec_neg(pt))
    res, addend = None, pt
    while k > 0:
        if k & 1: res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return res

def main():
    G = (Gx, Gy)
    phiG = ((BETA * Gx) % P, Gy)
    assert phiG == ec_mul(LAM, G)
    rng = random.Random(202604302)
    for _ in range(25):
        k = rng.randrange(1, N)
        q1 = (k * B2 + N // 2) // N
        q2 = (k * (-B1) + N // 2) // N
        k1 = k - q1 * A1 - q2 * A2
        k2 = -q1 * B1 - q2 * B2
        lhs = ec_add(ec_mul(k1, G), ec_mul(k2, phiG))
        rhs = ec_mul(k, G)
        assert lhs == rhs
    print("SECP256K1_GLV_SHAMIR_EQ=25/25")
    print("PASS: R250_j0.2 secp256k1 GLV Shamir double-scalar group identity verified.")

if __name__ == "__main__":
    main()

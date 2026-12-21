import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def mul(k, P):
    R = None; Q = P
    while k > 0:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

B = 1 << 64
mask = B - 1
G1 = mul(B, G)
G2 = mul(B * B, G)
G3 = mul(B * B * B, G)

rng = random.Random(16203)
for _ in range(30):
    k = rng.randrange(1, n)
    k0 = k & mask
    k1 = (k >> 64) & mask
    k2 = (k >> 128) & mask
    k3 = k >> 192
    quad = add(add(mul(k0, G), mul(k1, G1)), add(mul(k2, G2), mul(k3, G3)))
    assert quad == mul(k, G)

print("PASS: Real secp256k1 64-bit quad-radix precomputed table evaluation verified on 30/30 256-bit scalars.")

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
        s = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        s = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (s * s - x1 - x2) % p
    return (x3, (s * (x1 - x3) - y1) % p)

def mul(k, P):
    R = None; Q = P
    while k > 0:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

H = mul(0x123456789ABCDEF, G)
rng = random.Random(18701)
for _ in range(20):
    m1, r1 = rng.randrange(1, n), rng.randrange(1, n)
    m2, r2 = rng.randrange(1, n), rng.randrange(1, n)
    C1 = add(mul(m1, G), mul(r1, H))
    C2 = add(mul(m2, G), mul(r2, H))
    assert add(C1, C2) == add(mul((m1 + m2) % n, G), mul((r1 + r2) % n, H))

print("PASS: Pedersen commitment additive homomorphism verified on 20/20 256-bit secp256k1 pairs.")

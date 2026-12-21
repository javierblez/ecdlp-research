import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P): return None if P is None else (P[0], (-P[1]) % p)

def ec_mul_bin(k, P):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S)
        S = ec_add(S, S); k >>= 1
    return R

def ec_mul_naf(k, P):
    digits = []
    t = k
    while t > 0:
        if t & 1:
            d = 2 - (t & 3); t -= d
        else:
            d = 0
        digits.append(d); t >>= 1
    negP = ec_neg(P)
    R = None
    for d in reversed(digits):
        R = ec_add(R, R)
        if d == 1: R = ec_add(R, P)
        elif d == -1: R = ec_add(R, negP)
    return R

G = (Gx, Gy)
rng = random.Random(15802)
for _ in range(50):
    k = rng.randint(1, 1 << 64)
    assert ec_mul_naf(k, G) == ec_mul_bin(k, G)

print("PASS: NAF signed-digit scalar multiplication matched binary scalar mul on 50/50 real secp256k1 scalars.")

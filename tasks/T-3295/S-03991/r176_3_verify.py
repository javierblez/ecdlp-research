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
    k %= n
    R = None; Q = P
    while k > 0:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

rng = random.Random(17603)
lhs_s = 0
rhs_pt = None
for i in range(50):
    x = rng.randrange(1, n); X = mul(x, G)
    k = rng.randrange(1, n); R = mul(k, G)
    e = rng.randrange(1, n)
    s = (k + e * x) % n
    w = 1 if i == 0 else rng.randrange(1, n)
    lhs_s = (lhs_s + w * s) % n
    rhs_pt = add(rhs_pt, add(mul(w, R), mul((w * e) % n, X)))

assert mul(lhs_s, G) == rhs_pt
print("PASS: Real secp256k1 randomized batch Schnorr verification passed on 50/50 256-bit signatures.")

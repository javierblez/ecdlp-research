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

rng = random.Random(17601)
for _ in range(20):
    x = rng.randrange(1, n)
    X = mul(x, G)
    k = rng.randrange(1, n)
    R = mul(k, G)
    e1, e2 = rng.randrange(1, n), rng.randrange(1, n)
    if e1 == e2: continue
    s1 = (k + e1 * x) % n
    s2 = (k + e2 * x) % n
    assert mul(s1, G) == add(R, mul(e1, X))
    assert mul(s2, G) == add(R, mul(e2, X))
    x_rec = ((s1 - s2) * pow((e1 - e2) % n, -1, n)) % n
    assert x_rec == x

print("PASS: Real 256-bit secp256k1 Schnorr Forking-Lemma witness extraction verified on 20/20 keys.")

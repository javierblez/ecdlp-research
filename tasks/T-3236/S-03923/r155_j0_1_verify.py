import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
b = 7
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

rng = random.Random(15501)
P = G
for _ in range(200):
    u = rng.randrange(1, p)
    u2, u3, u6 = pow(u, 2, p), pow(u, 3, p), pow(u, 6, p)
    xp, yp = (u2 * P[0]) % p, (u3 * P[1]) % p
    assert (yp * yp) % p == (pow(xp, 3, p) + u6 * b) % p
    P = add(P, G)

print("PASS: j=0 6th-power isomorphism E_b -> E_{u^6*b} verified on 200/200 real secp256k1 points.")

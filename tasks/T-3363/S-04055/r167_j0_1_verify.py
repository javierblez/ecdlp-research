import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
B = 7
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

def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2*(x1 + x2)*(x1*x2)*x3 + (x1*x2)**2 - 4*B*(x1 + x2 + x3)) % p

rng = random.Random(16701)
for _ in range(30):
    P = mul(rng.randrange(1, n), G)
    Q = mul(rng.randrange(1, n), G)
    R = add(P, Q)
    x1, x2, x3 = P[0], Q[0], R[0]
    assert f3(x1, x2, x3) == 0
    assert f3(x2, x1, x3) == 0
    assert f3(x1, x3, x2) == 0

print("PASS: Semaev f_3 S_3 symmetry and vanishing f_3(x_P, x_Q, x_{P+Q}) == 0 mod p verified on 30/30 real secp256k1 point triples.")

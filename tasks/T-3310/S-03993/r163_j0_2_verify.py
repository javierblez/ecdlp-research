import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
a1, b1 = 0x3086D221A7D46BCDE86C90E49284EB15, -0xE4437ED6010E88286F547FA90ABFE4C3
a2, b2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8, 0x3086D221A7D46BCDE86C90E49284EB15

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

def glv_shamir(k, P):
    c1 = (b2 * k + n // 2) // n
    c2 = (-b1 * k + n // 2) // n
    k1 = k - c1 * a1 - c2 * a2
    k2 = -(c1 * b1 + c2 * b2)
    P1 = P if k1 >= 0 else (P[0], (-P[1]) % p)
    k1 = abs(k1)
    phiP = ((beta * P[0]) % p, P[1])
    P2 = phiP if k2 >= 0 else (phiP[0], (-phiP[1]) % p)
    k2 = abs(k2)
    P12 = add(P1, P2)
    R = None
    bits = max(k1.bit_length(), k2.bit_length())
    assert bits <= 128
    for i in range(bits - 1, -1, -1):
        R = add(R, R)
        b_1, b_2 = (k1 >> i) & 1, (k2 >> i) & 1
        if b_1 and b_2: R = add(R, P12)
        elif b_1: R = add(R, P1)
        elif b_2: R = add(R, P2)
    return R

rng = random.Random(16302)
for _ in range(25):
    k = rng.randrange(1, n)
    assert glv_shamir(k, G) == mul(k, G)

print("PASS: Real secp256k1 signed-GLV Shamir multiplication (<= 128 doublings) verified on 25/25 256-bit keys.")

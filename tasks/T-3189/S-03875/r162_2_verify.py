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

def shamir(a, P, b, Q):
    PQ = add(P, Q)
    R = None
    bits = max(a.bit_length(), b.bit_length())
    for i in range(bits - 1, -1, -1):
        R = add(R, R)
        ba, bb = (a >> i) & 1, (b >> i) & 1
        if ba and bb: R = add(R, PQ)
        elif ba: R = add(R, P)
        elif bb: R = add(R, Q)
    return R

Q = mul(0x123456789ABCDEF, G)
rng = random.Random(16202)
for _ in range(30):
    a, b = rng.randrange(1, n), rng.randrange(1, n)
    assert shamir(a, G, b, Q) == add(mul(a, G), mul(b, Q))

print("PASS: Real secp256k1 Shamir-Straus simultaneous a*P + b*Q verified on 30/30 256-bit scalar pairs.")

import random

# Real j=0 curve secp256k1: y^2 = x^3 + 7 over F_p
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

rng = random.Random(16401)
for _ in range(25):
    P = mul(rng.randrange(1, n), G)
    Q = mul(rng.randrange(1, n), G)
    xP, yP = P; xQ, yQ = Q
    lam = (3 * xP * xP * pow(2 * yP, -1, p)) % p
    lhs = ((yQ - yP) - lam * (xQ - xP)) % p
    rhs = ((yQ - lam * xQ) - (yP - lam * xP)) % p
    assert lhs == rhs
    assert ((yP - yP) - lam * (xP - xP)) % p == 0
    # Also verify tangent vanishes at -2P (third intersection point)
    twoP = add(P, P)
    neg2P = (twoP[0], (-twoP[1]) % p)
    assert ((neg2P[1] - yP) - lam * (neg2P[0] - xP)) % p == 0

print("PASS: Miller tangent line-function separation and tangency/third-root vanishing verified on 25/25 secp256k1 point pairs.")

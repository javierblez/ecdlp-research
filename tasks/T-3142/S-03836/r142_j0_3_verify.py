p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
assert p % 4 == 3
exp = (p + 1) // 4
assert 4 * exp == p + 1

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

G = (Gx, Gy)
P = G
for _ in range(100):
    x, y = P
    rhs = (pow(x, 3, p) + 7) % p
    y_rec = pow(rhs, exp, p)
    if (y_rec & 1) != (y & 1):
        y_rec = p - y_rec
    assert y_rec == y
    P = ec_add(P, G)

print("PASS: Real secp256k1 compressed-point square-root decompression y = (x^3 + 7)^((p+1)/4) mod p verified on 100/100 points.")

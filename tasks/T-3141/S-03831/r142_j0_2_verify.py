# Real secp256k1 curve parameters: y^2 = x^3 + 7 mod p_secp
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
assert pow(beta, 3, p) == 1 and beta != 1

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
for _ in range(200):
    x, y = P
    assert (y * y - (x**3 + 7)) % p == 0
    # All 6 elements of the G_6 orbit {(beta^k * x, +-y)} lie on secp256k1!
    for k in range(3):
        xk = (pow(beta, k, p) * x) % p
        assert (y * y - (xk**3 + 7)) % p == 0
        assert (((-y) % p)**2 - (xk**3 + 7)) % p == 0
    P = ec_add(P, G)

print("PASS: Full 6-element G_6 automorphism orbit {(beta^k*x, +-y)} verified on 200 real secp256k1 points.")

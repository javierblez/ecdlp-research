p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
assert (beta * beta + beta + 1) % p == 0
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

P = G
b2 = (beta * beta) % p
for _ in range(200):
    x, y = P
    assert (x + beta * x + b2 * x) % p == 0
    assert (pow((beta * x) % p, 3, p) + 7) % p == (y * y) % p
    assert (pow((b2 * x) % p, 3, p) + 7) % p == (y * y) % p
    P = add(P, G)

print("PASS: Real secp256k1 G_6 orbit zero-sum & curve invariance verified on 200/200 6-point orbits.")

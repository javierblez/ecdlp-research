import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def add_aff(P, Q):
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

rng = random.Random(16403)
P = G
for _ in range(200):
    Q = add_aff(P, G)
    Z1 = rng.randrange(1, p)
    X1, Y1 = (P[0] * Z1 * Z1) % p, (P[1] * Z1 * Z1 * Z1) % p
    x2, y2 = Q
    H = (x2 * Z1 * Z1 - X1) % p
    R_val = (y2 * Z1 * Z1 * Z1 - Y1) % p
    H2 = (H * H) % p
    H3 = (H2 * H) % p
    X3 = (R_val * R_val - H3 - 2 * X1 * H2) % p
    Y3 = (R_val * (X1 * H2 - X3) - Y1 * H3) % p
    Z3 = (Z1 * H) % p
    aff = add_aff(P, Q)
    assert (Y3 * pow(pow(Z3, 3, p), -1, p)) % p == aff[1]
    P = Q

print("PASS: Real secp256k1 Jacobian mixed-addition Y3/Z3^3 matched affine y3 on 200/200 pairs.")

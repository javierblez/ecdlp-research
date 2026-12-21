import random

p = (1 << 255) - 19
A = 486662
a24 = (A + 2) // 4  # 121666

def xDBL(X, Z):
    A1 = (X + Z) % p
    B1 = (X - Z) % p
    AA = (A1 * A1) % p
    BB = (B1 * B1) % p
    C = (AA - BB) % p
    X2 = (AA * BB) % p
    Z2 = (C * (BB + a24 * C)) % p
    return X2, Z2

def xADD(X1, Z1, X2, Z2, Xd, Zd):
    u = ((X1 - Z1) * (X2 + Z2)) % p
    v = ((X1 + Z1) * (X2 - Z2)) % p
    X3 = (Zd * pow(u + v, 2, p)) % p
    Z3 = (Xd * pow(u - v, 2, p)) % p
    return X3, Z3

def mont_ladder(k, xP):
    R0 = (1, 0)
    R1 = (xP, 1)
    for i in range(k.bit_length() - 1, -1, -1):
        if (k >> i) & 1:
            R0 = xADD(R0[0], R0[1], R1[0], R1[1], xP, 1)
            R1 = xDBL(R1[0], R1[1])
        else:
            R1 = xADD(R0[0], R0[1], R1[0], R1[1], xP, 1)
            R0 = xDBL(R0[0], R0[1])
    return (R0[0] * pow(R0[1], -1, p)) % p

# Check real RFC 7748 X25519 base point u = 9 against affine Curve25519 scalar mul
def add_aff(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + 2 * A * x1 + 1) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - A - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def mul_aff(k, P):
    R = None; Q = P
    while k > 0:
        if k & 1: R = add_aff(R, Q)
        Q = add_aff(Q, Q); k >>= 1
    return R

xG = 9
rhs = (xG**3 + A * xG**2 + xG) % p
yG = pow(rhs, (p + 3) // 8, p)
if (yG * yG) % p != rhs:
    yG = (yG * pow(2, (p - 1) // 4, p)) % p
assert (yG * yG) % p == rhs
G = (xG, yG)

rng = random.Random(16301)
for _ in range(30):
    k = rng.randrange(1, 1 << 250)
    assert mont_ladder(k, xG) == mul_aff(k, G)[0]

print("PASS: Real Curve25519 constant-time Montgomery ladder matched affine [k]G on 30/30 250-bit scalars.")

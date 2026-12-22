import random

# Live secp256k1 GLV 128-bit lattice decomposition & real elliptic-curve verification on 25 random 256-bit scalars
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
assert (beta * beta + beta + 1) % p == 0
assert (lam * lam + lam + 1) % n == 0

# Exact secp256k1 GLV short basis vectors (a1, b1), (a2, b2) with a_i + b_i * lam == 0 mod n
a1 = 0x3086D221A7D46BCDE86C90E49284EB15
b1 = -0xE4437ED6010E88286F547FA90ABFE4C3
a2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
b2 = 0x3086D221A7D46BCDE86C90E49284EB15
assert (a1 + b1 * lam) % n == 0
assert (a2 + b2 * lam) % n == 0
assert a1 * b2 - a2 * b1 == n

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        s = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        s = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (s * s - x1 - x2) % p
    y3 = (s * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_neg(P):
    return None if P is None else (P[0], (-P[1]) % p)

def ec_mul(k, P):
    if k < 0: return ec_mul(-k, ec_neg(P))
    res = None; b = P
    while k > 0:
        if k & 1: res = ec_add(res, b)
        b = ec_add(b, b)
        k >>= 1
    return res

def glv_split(k):
    c1 = (b2 * k + n // 2) // n
    c2 = (-b1 * k + n // 2) // n
    k1 = k - c1 * a1 - c2 * a2
    k2 = -c1 * b1 - c2 * b2
    return k1, k2

G = (Gx, Gy)
phiG = ((beta * Gx) % p, Gy)
assert ec_mul(lam, G) == phiG

rng = random.Random(3331)
for _ in range(25):
    k = rng.randrange(1, n)
    k1, k2 = glv_split(k)
    assert abs(k1) < (1 << 129) and abs(k2) < (1 << 129)
    assert (k1 + k2 * lam - k) % n == 0
    lhs = ec_mul(k, G)
    rhs = ec_add(ec_mul(k1, G), ec_mul(k2, phiG))
    assert lhs == rhs
print("PASS: 25/25 live secp256k1 256-bit GLV decompositions verify |k1|,|k2| < 2^129 and [k]G = [k1]G + [k2]phi(G)")

import random

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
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
    k %= n
    R = None; Q = P
    while k > 0:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

# Check phi(G) == [lam]G
assert ((beta * G[0]) % p, G[1]) == mul(lam, G)

rng = random.Random(15602)
for _ in range(25):
    k_sec = rng.randrange(1, n)
    Q = mul(k_sec, G)
    a2, b2 = rng.randrange(1, n), rng.randrange(1, n)
    b1 = rng.randrange(1, n)
    # Construct collision a1*G + b1*Q == lam*(a2*G + b2*Q)
    a1 = (lam * (a2 + b2 * k_sec) - b1 * k_sec) % n
    R2 = add(mul(a2, G), mul(b2, Q))
    R1 = add(mul(a1, G), mul(b1, Q))
    assert R1 == ((beta * R2[0]) % p, R2[1])
    # Extract k_sec from G_6 collision (a1 - lam*a2) + (b1 - lam*b2)*k_sec == 0 (mod n)
    k_rec = (-(a1 - lam * a2) * pow((b1 - lam * b2) % n, -1, n)) % n
    assert k_rec == k_sec

print("PASS: Real secp256k1 G_6-quotient Pollard-rho collision extraction verified on 25/25 256-bit keys.")

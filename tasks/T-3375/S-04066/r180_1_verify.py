import random

# Real smooth-order curve y^2 = x^3 + 7 over F_10007 (supersingular, #E = 10008 = 2^3 * 3^2 * 139)
p = 10007
n = 10008
assert n == 8 * 9 * 139

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        s = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        s = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (s * s - x1 - x2) % p
    return (x3, (s * (x1 - x3) - y1) % p)

def ec_mul(k, P):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q)
        Q = ec_add(Q, Q); k >>= 1
    return R

# Find point P of exact order n = 10008 (or order dividing n with nontrivial 139-torsion)
P = next((x, y) for x in range(1, p) for y in range(1, p)
         if (y*y - (x**3 + 7)) % p == 0
         and ec_mul(n // 2, (x, y)) is not None
         and ec_mul(n // 3, (x, y)) is not None
         and ec_mul(n // 139, (x, y)) is not None)
assert ec_mul(n, P) is None

rng = random.Random(18001)
for q in (8, 9, 139):
    r = n // q
    Pq = ec_mul(r, P)
    assert ec_mul(q, Pq) is None and Pq is not None
    for _ in range(10):
        k = rng.randrange(1, n)
        Q = ec_mul(k, P)
        assert ec_mul(r, Q) == ec_mul(k % q, Pq)

print(f"PASS: Pohlig-Hellman subgroup projection verified on 30/30 instances across q in (8, 9, 139) on E(F_{p}) (#E={n}).")

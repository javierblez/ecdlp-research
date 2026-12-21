import random

p = 1009
a_c, b_c = 1, 1
def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + a_c) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def mul(k, P):
    if k < 0:
        P = (P[0], (-P[1]) % p) if P is not None else None
        k = -k
    R = None; Q = P
    while k > 0:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

# Pick generator on y^2 = x^3 + x + 1 mod 1009
P = next((x, y) for x in range(1, p) for y in range(1, p) if (y*y - (x**3 + x + 1)) % p == 0)
Q = mul(37, P)
rng = random.Random(16903)
for _ in range(200):
    a, b = rng.randrange(-500, 500), rng.randrange(-500, 500)
    R = add(mul(a, P), mul(b, Q))
    negR = (R[0], (-R[1]) % p) if R is not None else None
    assert negR == add(mul(-a, P), mul(-b, Q))

print("PASS: Negated scalar tracking -(a*P + b*Q) = (-a)*P + (-b)*Q verified across 200/200 walk steps on E(F_1009).")

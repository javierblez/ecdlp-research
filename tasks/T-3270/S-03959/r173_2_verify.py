import random

p, q = 1013, 13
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
    return (x3, (lam * (x1 - x3) - y1) % p)

def ec_mul(k, P):
    R = None; Q = P
    while k > 0:
        if k & 1: R = ec_add(R, Q)
        Q = ec_add(Q, Q); k >>= 1
    return R

def ec_neg(P):
    return None if P is None else (P[0], (-P[1]) % p)

P = None
for x in range(1, p):
    rhs = (x**3 + 1) % p
    for y in range(1, p):
        if (y * y) % p == rhs:
            cand = ec_mul(6, (x, y))
            if cand is not None and ec_mul(q, cand) is not None and ec_mul(q * q, cand) is None:
                P = cand; break
    if P is not None: break
qP = ec_mul(q, P)
tbl = {ec_mul(d, qP): d for d in range(q)}

rng = random.Random(17302)
for _ in range(30):
    k = rng.randrange(q * q)
    Q = ec_mul(k, P)
    k0 = tbl[ec_mul(q, Q)]
    Q_rem = ec_add(Q, ec_neg(ec_mul(k0, P)))
    k1 = tbl[Q_rem]
    assert k0 + q * k1 == k

print("PASS: Full prime-power Pohlig-Hellman lifting (digit 0 + residual shift Q - k0*P = k1*(q*P)) solved 30/30 instances mod 169.")

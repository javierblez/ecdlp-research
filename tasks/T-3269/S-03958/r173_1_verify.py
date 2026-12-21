import random

# E(F_1019): y^2 = x^3 + 1 has order 1020 = 2^2 * 3 * 5 * 17 -> has 2^2 prime-power subgroup!
# Better: p = 1009, y^2 = x^3 + 7 has order divisible by 3^2 or let's pick p = 1019 -> order 1020 has q=2, q^2=4;
# Even better: p = 1007 -> not prime; p = 1013 = 2 mod 3 -> #E(F_1013) = 1014 = 2 * 3 * 13^2! q = 13, q^2 = 169!
p, q = 1013, 13
assert (p + 1) == 6 * q * q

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

# Find point P of exact order q^2 = 169 on y^2 = x^3 + 1 mod 1013
P = None
for x in range(1, p):
    rhs = (x**3 + 1) % p
    for y in range(1, p):
        if (y * y) % p == rhs:
            cand = ec_mul(6, (x, y))
            if cand is not None and ec_mul(q, cand) is not None and ec_mul(q * q, cand) is None:
                P = cand; break
    if P is not None: break
assert P is not None
qP = ec_mul(q, P)
tbl = {ec_mul(d, qP): d for d in range(q)}

rng = random.Random(17301)
for _ in range(30):
    k = rng.randrange(q * q)
    Q = ec_mul(k, P)
    # Digit 0 isolation: q * Q = k0 * (q * P)
    k0 = tbl[ec_mul(q, Q)]
    assert k0 == k % q

print("PASS: Prime-power Pohlig-Hellman digit-0 isolation q*Q = k0*(q*P) verified on 30/30 instances (q=13, q^2=169).")

import random

# j=0 sextic isomorphism E_b: y^2 = x^3 + b -> E_{b*u^6}: (u^3*y)^2 = (u^2*x)^3 + b*u^6
p = 2003
b = 7
def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p):
    R = None; S = P
    while k > 0:
        if k & 1: R = ec_add(R, S, p)
        S = ec_add(S, S, p)
        k >>= 1
    return R

pts = []
for x in range(p):
    rhs = (x**3 + b) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        pts.append((x, y))
    if len(pts) >= 200:
        break

rng = random.Random(13101)
for P in pts:
    u = rng.randint(2, p - 1)
    u2, u3, u6 = pow(u, 2, p), pow(u, 3, p), pow(u, 6, p)
    b2 = (b * u6) % p
    psi = lambda Q: None if Q is None else ((u2 * Q[0]) % p, (u3 * Q[1]) % p)
    P2 = psi(P)
    assert (P2[1]**2 - (P2[0]**3 + b2)) % p == 0
    # Verify ECDLP transport: psi(k*P) == k*psi(P)
    k = rng.randint(2, 50)
    assert psi(ec_mul(k, P, p)) == ec_mul(k, P2, p)

print(f"PASS: j=0 sextic isomorphism & ECDLP transport verified on {len(pts)}/200 points mod {p}.")

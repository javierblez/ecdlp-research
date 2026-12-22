import random

# Verify G_6 = <-omega> endomorphism orbit closure on 25/25 live 4-point Semaev relations over F_1009
p = 1009
b = 7
omega = next(pow(g, (p - 1)//3, p) for g in range(2, p) if pow(g, (p - 1)//3, p) != 1)

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def phi_g6(P, e, sign):
    return ((pow(omega, e, p) * P[0]) % p, (sign * P[1]) % p)

pts = []
for x in range(p):
    rhs = (x**3 + b) % p
    if pow(rhs, (p - 1)//2, p) == 1:
        y = next(yy for yy in range(1, p) if (yy*yy - rhs) % p == 0)
        pts.append((x, y))
        pts.append((x, p - y))

rng = random.Random(3303)
checked = 0
while checked < 25:
    P1, P2, P3 = rng.choice(pts), rng.choice(pts), rng.choice(pts)
    S = ec_add(ec_add(P1, P2), P3)
    if S is None: continue
    P4 = (S[0], (-S[1]) % p)
    assert ec_add(ec_add(ec_add(P1, P2), P3), P4) is None
    for e in (0, 1, 2):
        for sgn in (1, -1):
            Q1, Q2, Q3, Q4 = (phi_g6(P, e, sgn) for P in (P1, P2, P3, P4))
            assert ec_add(ec_add(ec_add(Q1, Q2), Q3), Q4) is None
    checked += 1
print("PASS: 25/25 live j=0 4-point Semaev relations (150/150 G_6 orbit images) verify exact orbit closure over F_1009")

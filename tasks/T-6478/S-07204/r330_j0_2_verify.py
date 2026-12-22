import random

# Verify Semaev f_4 split-relation elimination on j=0 curve y^2 = x^3 + 7 over F_1009:
# For 25/25 live 4-relations P1 + P2 + P3 + P4 = O, Q = P1 + P2 = -(P3 + P4) has x(Q) a common root
# of f_3(x1, x2, X) = 0 and f_3(x3, x4, X) = 0!
p = 1009
b = 7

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

def f3(x1, x2, x3):
    return ((x1 - x2)**2 * x3**2 - 2 * ((x1 + x2) * (x1 * x2) + 2 * b) * x3 + ((x1 * x2)**2 - 4 * b * (x1 + x2))) % p

pts = []
for x in range(p):
    rhs = (x**3 + b) % p
    if pow(rhs, (p - 1)//2, p) == 1:
        y = next(yy for yy in range(1, p) if (yy*yy - rhs) % p == 0)
        pts.append((x, y))
        pts.append((x, p - y))

rng = random.Random(3302)
checked = 0
while checked < 25:
    P1, P2, P3 = rng.choice(pts), rng.choice(pts), rng.choice(pts)
    Q = ec_add(P1, P2)
    S = ec_add(Q, P3)
    if Q is None or S is None: continue
    P4 = (S[0], (-S[1]) % p)
    if len({P1[0], P2[0], P3[0], P4[0], Q[0]}) < 5: continue
    R = ec_add(P3, P4)
    assert R == (Q[0], (-Q[1]) % p)
    assert f3(P1[0], P2[0], Q[0]) == 0
    assert f3(P3[0], P4[0], Q[0]) == 0
    checked += 1
print("PASS: 25/25 live j=0 4-relations verify P1+P2=-(P3+P4) and common Semaev f_3 resultant root x(Q) over F_1009")

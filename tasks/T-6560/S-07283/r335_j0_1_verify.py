# Verify exact Velu 2-isogeny phi: E(y^2 = x^3 - r^3) -> E'(Y^2 = X^3 - 15*r^2*X - 22*r^3) (j=0 -> j=54000)
# on 25 live points over F_1009, checking homomorphism property phi(P + Q) = phi(P) + phi(Q) and j' = 54000
p = 1009
r = 5
A1, B1 = 0, (-r**3) % p
A2, B2 = (-15 * r * r) % p, (-22 * r**3) % p
# Check j' = 54000 mod p
num = (1728 * 4 * pow(A2, 3, p)) % p
den = (4 * pow(A2, 3, p) + 27 * pow(B2, 2, p)) % p
assert (num * pow(den, p - 2, p)) % p == 54000 % p

def ec_add(P, Q, A):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        s = ((3 * x1 * x1 + A) * pow(2 * y1, p - 2, p)) % p
    else:
        s = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (s * s - x1 - x2) % p
    y3 = (s * (x1 - x3) - y1) % p
    return (x3, y3)

def phi2(P):
    if P is None or P[0] == r: return None
    x, y = P
    d = (x - r) % p
    inv_d = pow(d, p - 2, p)
    inv_d2 = (inv_d * inv_d) % p
    X = (x + 3 * r * r * inv_d) % p
    Y = (y * (1 - 3 * r * r * inv_d2)) % p
    return (X, Y)

pts = []
for x in range(p):
    if x == r: continue
    rhs = (x**3 + B1) % p
    if pow(rhs, (p - 1)//2, p) == 1:
        y = next(yy for yy in range(1, p) if (yy*yy - rhs) % p == 0)
        pts.append((x, y))
        if len(pts) >= 30: break

for i in range(25):
    P, Q = pts[i], pts[i + 1]
    iP, iQ = phi2(P), phi2(Q)
    assert (iP[1]**2 - (iP[0]**3 + A2 * iP[0] + B2)) % p == 0
    PQ = ec_add(P, Q, A1)
    assert phi2(PQ) == ec_add(iP, iQ, A2)
print("PASS: 25/25 live pairs on y^2=x^3-125 over F_1009 verify Velu 2-isogeny homomorphism to j=54000 curve")

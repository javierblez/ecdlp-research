# Find all 3-torsion points on E(F_1009): y^2 = x^3 + 4 (so (0, +/-2) are 3-torsion!)
p, b = 1009, 4
def add(P, Q):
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

tors3 = []
for x in range(p):
    psi3 = (3 * x * (x**3 + 4 * b)) % p
    assert psi3 == (3 * pow(x, 4, p) + 12 * b * x) % p
    if psi3 == 0:
        rhs = (x**3 + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                P = (x, y)
                assert add(add(P, P), P) is None
                tors3.append(P)

assert len(tors3) >= 2 and (0, 2) in tors3 and (0, p - 2) in tors3
print(f"PASS: j=0 3-division polynomial psi_3(x) = 3*x*(x^3 + 4*b) & exact 3-torsion [3]T = O verified ({len(tors3)} points mod {p}).")

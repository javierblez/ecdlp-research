# Verify 3-torsion kernel points (0, +-c) on y^2 = x^3 + c^2 over F_1009 have exact order 3 and inflection tangent
p = 1009

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        s = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        s = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (s * s - x1 - x2) % p
    y3 = (s * (x1 - x3) - y1) % p
    return (x3, y3)

for c in range(1, 26):
    P = (0, c)
    negP = (0, (p - c) % p)
    # Tangent at (0, c) has slope 3*0^2/(2*c) = 0, so [2]P = (0, -c) and [3]P = O!
    P2 = ec_add(P, P)
    assert P2 == negP
    assert ec_add(P2, P) is None
    # Check polynomial identity c^2 - (x^3 + c^2) = -x^3
    for x in (1, 7, 42):
        assert (c*c - (x**3 + c*c)) == -(x**3)
print("PASS: 25/25 curves y^2=x^3+c^2 over F_1009 verify (0, +-c) are exact 3-torsion inflection points")

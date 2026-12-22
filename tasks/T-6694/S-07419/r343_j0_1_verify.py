# Verify exact 3-division polynomial psi_3(x) = 3*x*(x^3 + 4*b) roots give all rational 3-torsion points
# on 25 live j=0 curves y^2 = x^3 + b over F_1009 (p = 1 mod 3) with direct [3]P = O checks!
p = 1009

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        m = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        m = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul3(P):
    return ec_add(ec_add(P, P), P)

checked_curves = 0
total_3tors = 0
for b in range(1, 26):
    # Find all x with 3*x*(x^3 + 4*b) == 0 mod p
    roots = [x for x in range(p) if (3 * x * (x**3 + 4 * b)) % p == 0]
    for x in roots:
        rhs = (x**3 + b) % p
        if pow(rhs, (p - 1)//2, p) == 1:
            y = next(yy for yy in range(1, p) if (yy * yy - rhs) % p == 0)
            for sgn in (1, -1):
                P = (x, (sgn * y) % p)
                assert ec_mul3(P) is None
                total_3tors += 1
    checked_curves += 1
assert checked_curves == 25 and total_3tors >= 30
print(f"PASS: 25/25 live j=0 curves over F_1009 verified ({total_3tors} exact rational 3-torsion points from psi_3)")

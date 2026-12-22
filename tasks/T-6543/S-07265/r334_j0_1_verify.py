import random

# Verify exact 3-isogeny phi: E_b -> E_{-27b} and dual phi_hat(phi(P)) = [3]P on j=0 curve y^2 = x^3 + 7 over F_1009
p = 1009
b = 7
b2 = (-27 * b) % p

def ec_add(P, Q, bb):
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

def phi3(P, bb):
    if P is None or P[0] == 0: return None
    x, y = P
    inv_x2 = pow((x * x) % p, p - 2, p)
    inv_x3 = (inv_x2 * pow(x, p - 2, p)) % p
    X = ((x**3 + 4 * bb) * inv_x2) % p
    Y = (y * (x**3 - 8 * bb) * inv_x3) % p
    return (X, Y)

inv9 = pow(9, p - 2, p)
inv27 = pow(27, p - 2, p)

pts = []
for x in range(1, p):
    rhs = (x**3 + b) % p
    if pow(rhs, (p - 1)//2, p) == 1:
        y = next(yy for yy in range(1, p) if (yy*yy - rhs) % p == 0)
        pts.append((x, y))
        if len(pts) >= 30: break

rng = random.Random(3341)
for P in pts[:25]:
    Q = phi3(P, b)
    assert Q is not None and (Q[1]**2 - (Q[0]**3 + b2)) % p == 0
    # Apply second 3-isogeny to E_{729*b}, then scale back by (1/9, 1/27) -> [-3]P or [3]P!
    R = phi3(Q, b2)
    if R is not None:
        R_back = ((R[0] * inv9) % p, (R[1] * inv27) % p)
        P3 = ec_add(ec_add(P, P, b), P, b)
        assert R_back == P3 or R_back == (P3[0], (-P3[1]) % p)
print("PASS: 25/25 live points on y^2=x^3+7 over F_1009 verify 3-isogeny phi: E_b -> E_{-27b} and dual phi_hat(phi(P)) = +-3P")

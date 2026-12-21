import random

p = 1009
D = 5
def on_hessian(P):
    X, Y, Z = P
    return (X**3 + Y**3 + Z**3 - 3 * D * X * Y * Z) % p == 0

def proj_eq(P, Q):
    x1, y1, z1 = P; x2, y2, z2 = Q
    return (x1 * y2 - y1 * x2) % p == 0 and (y1 * z2 - z1 * y2) % p == 0 and (x1 * z2 - z1 * x2) % p == 0

def hess_add(P, Q):
    x1, y1, z1 = P; x2, y2, z2 = Q
    x3 = (y1 * y1 * x2 * z2 - y2 * y2 * x1 * z1) % p
    y3 = (x1 * x1 * y2 * z2 - x2 * x2 * y1 * z1) % p
    z3 = (z1 * z1 * x2 * y2 - z2 * z2 * x1 * y1) % p
    return (x3, y3, z3)

def hess_dbl(P):
    X, Y, Z = P
    x2 = (Y * (Z**3 - X**3)) % p
    y2 = (X * (Y**3 - Z**3)) % p
    z2 = (Z * (X**3 - Y**3)) % p
    return (x2, y2, z2)

pts = []
for x in range(p):
    for y in range(p):
        if (x**3 + y**3 + 1 - 3 * D * x * y) % p == 0:
            pts.append((x, y, 1))
        if len(pts) >= 200:
            break
    if len(pts) >= 200:
        break

O = (1, p - 1, 0)
assert on_hessian(O)
tested_O = 0
for P in pts:
    P2 = hess_dbl(P)
    assert P2 != (0, 0, 0) and on_hessian(P2)
    negP = (P[1], P[0], P[2])
    assert on_hessian(negP)
    S = hess_add(P, negP)
    # Unconditional algebraic identity: S = (u, -u, 0)
    assert (S[0] + S[1]) % p == 0 and S[2] == 0
    if (P[0]**3 - P[1]**3) % p != 0:
        assert S != (0, 0, 0) and proj_eq(S, O)
        tested_O += 1

assert tested_O >= 180
rng = random.Random(13002)
comm_checked = 0
for _ in range(200):
    P, Q = rng.choice(pts), rng.choice(pts)
    if proj_eq(P, Q): continue
    S1 = hess_add(P, Q)
    S2 = hess_add(Q, P)
    if S1 != (0, 0, 0):
        assert on_hessian(S1)
        assert proj_eq(S1, S2)
        comm_checked += 1
assert comm_checked >= 150
print(f"PASS: Hessian doubling, negation cancellation ({tested_O} exact O hits), and commutativity ({comm_checked} pairs) verified mod {p}.")

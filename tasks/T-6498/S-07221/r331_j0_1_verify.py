import random

# Verify exact mu_3 diagonal automorphism (X, Y, Z) -> (w*X, w^2*Y, Z) and Hessian addition law
# on 25 Hessian cubics X^3 + Y^3 + Z^3 = 3*d*X*Y*Z over F_1009 (p = 1 mod 3)
p = 1009
omega = next(pow(g, (p - 1)//3, p) for g in range(2, p) if pow(g, (p - 1)//3, p) != 1)
assert pow(omega, 3, p) == 1

def on_hessian(P, d):
    X, Y, Z = P
    return (X**3 + Y**3 + Z**3 - 3 * d * X * Y * Z) % p == 0

def hessian_add(P1, P2):
    X1, Y1, Z1 = P1; X2, Y2, Z2 = P2
    X3 = (Y1*Y1*X2*Z2 - Y2*Y2*X1*Z1) % p
    Y3 = (X1*X1*Y2*Z2 - X2*X2*Y1*Z1) % p
    Z3 = (Z1*Z1*X2*Y2 - Z2*Z2*X1*Y1) % p
    return (X3, Y3, Z3)

rng = random.Random(3311)
for d in [0] + [rng.randrange(2, p) for _ in range(24)]:
    if (d**3 - 1) % p == 0: d = (d + 2) % p
    pts = []
    for Y in range(1, 50):
        y3p1 = (Y**3 + 1) % p
        tdy = (3 * d * Y) % p
        for X in range(1, p):
            if (X**3 + y3p1 - tdy * X) % p == 0:
                pts.append((X, Y, 1))
                if len(pts) >= 4: break
        if len(pts) >= 4: break
    assert len(pts) >= 2
    for P in pts:
        assert on_hessian(P, d)
        P_img = ((omega * P[0]) % p, (omega * omega * P[1]) % p, P[2])
        assert on_hessian(P_img, d)
    S = hessian_add(pts[0], pts[1])
    assert S != (0, 0, 0) and on_hessian(S, d)
print("PASS: 25/25 Hessian cubics (incl. d=0 j=0 Fermat cubic) verify mu_3 invariance and projective addition over F_1009")

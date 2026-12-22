#!/usr/bin/env python3
"""Check 50 Fermat round trips and 50 Weierstrass round trips over F_10007."""

p = 10007
d = 5
scale = (72 * d) % p


def fermat_points(limit):
    pts = []
    for U in range(1, p):
        for V in range(1, 40):
            if (U + V) % p == 0:
                continue
            rhs = ((pow(U, 3, p) + pow(V, 3, p)) * pow(d, -1, p)) % p
            W = pow(rhs, (2 * p - 1) // 3, p)
            if pow(W, 3, p) != rhs:
                continue
            pts.append((U, V, W))
            if len(pts) >= limit:
                return pts
    return pts


def weierstrass_points(limit):
    pts = []
    b = (-432 * d * d) % p
    for X in range(1, p):
        rhs = (pow(X, 3, p) + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        Y = pow(rhs, (p + 1) // 4, p)
        if (Y * Y) % p != rhs:
            continue
        pts.append((X, Y))
        if len(pts) >= limit:
            return pts
    return pts


fermat_ok = 0
for U, V, W in fermat_points(50):
    den = (U + V) % p
    X = (12 * d * W * pow(den, -1, p)) % p
    Y = (36 * d * (U - V) * pow(den, -1, p)) % p
    U2 = (36 * d + Y) % p
    V2 = (36 * d - Y) % p
    W2 = (6 * X) % p
    factor = (scale * pow(den, -1, p)) % p
    if (U2, V2, W2) != ((factor * U) % p, (factor * V) % p, (factor * W) % p):
        raise SystemExit("Fermat round trip failed")
    if (pow(U2, 3, p) + pow(V2, 3, p)) % p != (d * pow(W2, 3, p)) % p:
        raise SystemExit("Recovered Fermat point left the cubic")
    fermat_ok += 1

weier_ok = 0
for X, Y in weierstrass_points(50):
    U = (36 * d + Y) % p
    V = (36 * d - Y) % p
    W = (6 * X) % p
    den = (U + V) % p
    if den != scale:
        raise SystemExit("Weierstrass denominator was not 72*d")
    X2 = (12 * d * W * pow(den, -1, p)) % p
    Y2 = (36 * d * (U - V) * pow(den, -1, p)) % p
    if (X2, Y2) != (X, Y):
        raise SystemExit("Weierstrass round trip failed")
    weier_ok += 1

if fermat_ok != 50 or weier_ok != 50:
    raise SystemExit("Did not obtain 50 round trips in each direction")

print('{"ok": true, "fermat_roundtrips": 50, "weierstrass_roundtrips": 50}')

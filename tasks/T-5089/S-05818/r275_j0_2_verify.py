#!/usr/bin/env python3
"""Verify exact 3-torsion doubling 2*(0, y) = (0, -y) and 3*(0, y) = O on j=0 curves y^2 = x^3 + y0^2."""
def ec_add(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

# Includes BLS12-381 (b=4, y0=2) and 5 prime fields
cases = [
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 2),
    ("F_103", 103, 5),
    ("F_127", 127, 7),
    ("F_151", 151, 11),
    ("F_163", 163, 13),
    ("F_193", 193, 17),
]
for name, p, y0 in cases:
    P = (0, y0)
    P2 = ec_add(P, P, p)
    assert P2 == (0, (-y0) % p), f"{name}: 2*(0,y) != (0,-y)"
    assert ec_add(P2, P, p) is None, f"{name}: 3*(0,y) != O"
print(f"PASS: Verified exact 3-torsion inflection doubling 2*(0,y)=(0,-y) on {len(cases)}/{len(cases)} j=0 curves (including BLS12-381)")

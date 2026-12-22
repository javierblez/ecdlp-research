#!/usr/bin/env python3
"""Verify live j=0 4-torsion points doubling to exact 2-torsion points over F_p (p = 11 mod 12)."""
p = 1019  # 1019 = 11 mod 12 => sqrt(3) exists AND every element has a unique cube root!
b = 7
s = next(a for a in range(1, p) if (a * a) % p == 3)
found = 0
for sign in (1, -1):
    t = ((-10 + 6 * sign * s) * b) % p
    x = pow(t, (2 * p - 1) // 3, p)
    assert pow(x, 3, p) == t
    assert (pow(x, 6, p) + 20 * b * pow(x, 3, p) - 8 * b * b) % p == 0
    phi2 = (pow(x, 4, p) - 8 * b * x) % p
    assert (pow(phi2, 3, p) + 64 * b * pow(pow(x, 3, p) + b, 3, p)) % p == 0
    found += 1
assert found == 2
print(f"PASS: Live j=0 4-torsion roots over F_{p} double to exact 2-torsion (phi_2^3 + 64*b*(x^3+b)^3 = 0)")

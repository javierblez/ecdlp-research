#!/usr/bin/env python3
"""Verify Pasta (y^2 = x^3 + 5) doubling x-coordinate numerator 4*y^2*x_{2P} = x*(x^3 - 40) on Pallas & Vesta."""
curves = [
    ("Pallas", 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001),
    ("Vesta",  0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001),
]
for name, p in curves:
    def add(P, Q):
        x1, y1 = P; x2, y2 = Q
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p if x1 == x2 else ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)
    G = ((-1) % p, 2)
    P = G
    for _ in range(25):
        x, y = P
        assert (pow(3 * x * x, 2, p) - 8 * x * y * y) % p == (x * (pow(x, 3, p) - 40)) % p
        P = add(P, G)
print("PASS: Pasta doubling x-coordinate numerator x*(x^3 - 40) verified on Pallas (25/25) and Vesta (25/25)")

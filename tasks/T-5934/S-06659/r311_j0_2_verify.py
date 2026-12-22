#!/usr/bin/env python3
"""Verify Pasta (y^2 = x^3 + 5) CM endomorphism (zeta*x, y) curve preservation on Pallas & Vesta."""
curves = [
    ("Pallas", 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001),
    ("Vesta",  0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001),
]
for name, p in curves:
    # Find primitive cube root of unity zeta mod p
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    zeta = pow(g, (p - 1) // 3, p)
    assert (zeta * zeta + zeta + 1) % p == 0
    # Base point (-1, 2) lies on y^2 = x^3 + 5 since 4 = -1 + 5!
    x, y = (-1) % p, 2
    assert (y * y - (pow(x, 3, p) + 5)) % p == 0
    def add(P, Q):
        x1, y1 = P; x2, y2 = Q
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p if x1 == x2 else ((y2 - y1) * pow(x2 - x1, -1, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        return (x3, (lam * (x1 - x3) - y1) % p)
    P = (x, y)
    for _ in range(25):
        xp = (zeta * P[0]) % p
        assert (P[1] * P[1] - (pow(xp, 3, p) + 5)) % p == 0
        P = add(P, (x, y))
print("PASS: Pasta (y^2 = x^3 + 5) CM endomorphism (zeta*x, y) verified on Pallas (25/25) and Vesta (25/25)")

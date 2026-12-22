#!/usr/bin/env python3
"""Verify strict mu_3 CM invariance f_4(w*x1, w*x2, w*x3, w*x4) = f_4(x1, x2, x3, x4) on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4),
]
for name, p, b in curves:
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    w = pow(g, (p - 1) // 3, p)
    def f4(x1, x2, x3, x4):
        a1 = pow(x1 - x2, 2, p)
        b1 = (-2 * ((x1 + x2) * x1 * x2 + 2 * b)) % p
        c1 = (pow(x1 * x2, 2, p) - 4 * b * (x1 + x2)) % p
        a2 = pow(x3 - x4, 2, p)
        b2 = (-2 * ((x3 + x4) * x3 * x4 + 2 * b)) % p
        c2 = (pow(x3 * x4, 2, p) - 4 * b * (x3 + x4)) % p
        return (pow(a1 * c2 - a2 * c1, 2, p) - (a1 * b2 - a2 * b1) * (b1 * c2 - b2 * c1)) % p
    for k in range(1, 26):
        x1, x2, x3, x4 = (k*1013+5)%p, (k*2027+9)%p, (k*3037+13)%p, (k*4049+17)%p
        assert f4((w*x1)%p, (w*x2)%p, (w*x3)%p, (w*x4)%p) == f4(x1, x2, x3, x4)
print("PASS: Strict mu_3 CM invariance of Semaev f_4 verified on secp256k1 (25/25) and BLS12-381 (25/25)")

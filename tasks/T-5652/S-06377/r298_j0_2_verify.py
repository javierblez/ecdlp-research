#!/usr/bin/env python3
"""Verify mu_3 CM equivariance f_3(w*x1, w*x2, w*x3, b) = w * f_3(x1, x2, x3, b) on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4),
]
for name, p, b in curves:
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    w = pow(g, (p - 1) // 3, p)
    assert pow(w, 3, p) == 1 and w != 1
    def f3(x1, x2, x3):
        return ((x1 - x2)**2 * x3**2 - 2*((x1 + x2)*x1*x2 + 2*b)*x3 + (x1*x2)**2 - 4*b*(x1 + x2)) % p
    for k in range(1, 26):
        x1, x2, x3 = (k * 1009 + 3) % p, (k * 2017 + 7) % p, (k * 3023 + 11) % p
        assert f3((w * x1) % p, (w * x2) % p, (w * x3) % p) == (w * f3(x1, x2, x3)) % p
print("PASS: Semaev f_3 mu_3 CM equivariance verified on secp256k1 (25/25) and BLS12-381 (25/25)")

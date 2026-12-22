#!/usr/bin/env python3
"""Verify mu_3 CM equivariance psi_3(w*x) = w*psi_3(x) on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4),
]
for name, p, b in curves:
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    w = pow(g, (p - 1) // 3, p)
    psi3 = lambda x: (3 * x * (pow(x, 3, p) + 4 * b)) % p
    for k in range(1, 26):
        x = (k * 1009 + 7) % p
        assert psi3((w * x) % p) == (w * psi3(x)) % p
print("PASS: psi_3(w*x) = w*psi_3(x) CM equivariance verified on secp256k1 (25/25) and BLS12-381 (25/25)")

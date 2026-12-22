#!/usr/bin/env python3
"""Verify j=0 discriminant scaling Delta(u^6*b) = u^12*Delta(b) & mu_6 automorphism invariance on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4),
]
for name, p, b in curves:
    delta = (-432 * b * b) % p
    for k in range(1, 26):
        u = (k * 1019 + 11) % p
        bp = (pow(u, 6, p) * b) % p
        assert (-432 * bp * bp) % p == (pow(u, 12, p) * delta) % p
    # Check 6th roots of unity fix b
    g = 2
    while pow(g, (p - 1) // 6, p) in (1, p - 1) or pow(g, (p - 1) // 3, p) == 1:
        g += 1
    zeta6 = pow(g, (p - 1) // 6, p)
    for e in range(6):
        u6 = pow(zeta6, e, p)
        assert (pow(u6, 6, p) * b) % p == b
print("PASS: j=0 discriminant scaling & mu_6 invariance verified on secp256k1 and BLS12-381")

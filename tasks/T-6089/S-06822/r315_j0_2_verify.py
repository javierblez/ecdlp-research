#!/usr/bin/env python3
"""Verify j=0 Semaev f_3 CM mu_3-equivariance f_3(w*x1, w*x2, w*x3) = w * f_3(x1, x2, x3) on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4,
     0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe),
]
def f3(x1, x2, x3, b, p):
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
    e3 = (x1 * x2 * x3) % p
    return (e2 * e2 - 4 * e1 * (e3 + b)) % p

for name, p, b, w in curves:
    assert pow(w, 3, p) == 1 and w != 1
    for i in range(1, 26):
        x1, x2, x3 = (i * 101 + 3) % p, (i * 211 + 7) % p, (i * 307 + 11) % p
        assert f3((w * x1) % p, (w * x2) % p, (w * x3) % p, b, p) == (w * f3(x1, x2, x3, b, p)) % p
print("PASS: j=0 Semaev f_3 CM mu_3-equivariance verified on secp256k1 (25/25) and BLS12-381 (25/25)")

#!/usr/bin/env python3
"""Verify j=0 4-torsion polynomial CM mu_3-invariance f_4(w*x) = f_4(x) on secp256k1 & BLS12-381."""
curves = [
    ("secp256k1", 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F, 7,
     0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee),
    ("BLS12-381", 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab, 4,
     0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe),
]
def f4(x, b, p):
    return (pow(x, 6, p) + 20 * b * pow(x, 3, p) - 8 * b * b) % p

for name, p, b, w in curves:
    assert pow(w, 3, p) == 1 and w != 1
    for i in range(1, 26):
        x = (i * 1009 + 7) % p
        assert f4((w * x) % p, b, p) == f4(x, b, p)
print("PASS: 50/50 j=0 4-torsion polynomial CM mu_3-invariances verified on secp256k1 & BLS12-381")

#!/usr/bin/env python3
"""Verify Eisenstein positive-definite form 4*(a^2 - ab + b^2) = (2a - b)^2 + 3*b^2 on secp256k1 & BLS12-381 GLV bases."""
# secp256k1 GLV basis vectors
vecs = [
    ("secp256k1 v1", 0x3086d221a7d46bcde86c90e49284eb15, -0xe4437ed6010e88286f547fa90abfe4c3),
    ("secp256k1 v2", 0x114ca50f7a8e2f3f657c1108d9d44cfd8, 0x3086d221a7d46bcde86c90e49284eb15),
    # BLS12-381 r = z^4 - z^2 + 1 with z = -0xd201000000010000
    ("BLS12-381 v1", (-0xd201000000010000) ** 2, 1),
]
for name, a, b in vecs:
    lhs = 4 * (a * a - a * b + b * b)
    rhs = (2 * a - b) ** 2 + 3 * b * b
    assert lhs == rhs and lhs > 0
for k in range(-20, 21):
    a, b = k * 13 + 7, k * 19 - 5
    assert 4 * (a * a - a * b + b * b) == (2 * a - b) ** 2 + 3 * b * b >= 0
print("PASS: Eisenstein positive-definite quadratic form verified on secp256k1, BLS12-381, and 41 test vectors")

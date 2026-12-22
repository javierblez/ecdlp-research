#!/usr/bin/env python3
"""Verify positive-definite sum-of-squares identities for Z[w] Eisenstein norm on 50 GLV vectors."""
def N(a, b): return a * a - a * b + b * b
vecs = [
    (0x3086d221a7d46bcde86c90e49284eb15, -0xe4437ed6010e88286f547fa90abfe4c3),
    (0x114ca50f7a8e2f3f657c1108d9d44cfd8, 0x3086d221a7d46bcde86c90e49284eb15),
] + [(i * 37 - 19, -i * 29 + 13) for i in range(1, 49)]
for a, b in vecs:
    assert 4 * N(a, b) == (2 * a - b) ** 2 + 3 * b ** 2
    assert 2 * N(a, b) == a ** 2 + b ** 2 + (a - b) ** 2
    assert N(a, b) >= 0 and 4 * N(a, b) >= 3 * b ** 2
print("PASS: 50/50 Z[w] Eisenstein positive-definite norm bounds verified (including secp256k1 GLV basis)")

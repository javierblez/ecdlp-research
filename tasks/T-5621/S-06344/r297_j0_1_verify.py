#!/usr/bin/env python3
"""Verify Eisenstein norm multiplicativity & secp256k1 GLV short-vector norm N(v1) = n."""
N = lambda a, b: a * a - a * b + b * b
def mul_e(x, y):
    a1, b1 = x; a2, b2 = y
    return (a1 * a2 - b1 * b2, a1 * b2 + b1 * a2 - b1 * b2)

for k in range(-15, 16):
    x = (k * 7 + 3, k * 11 - 5)
    y = (k * 13 - 2, k * 17 + 9)
    p = mul_e(x, y)
    assert N(*x) * N(*y) == N(*p)

# Verify exact secp256k1 group order n = N(a1, b1) in Z[w]
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
a1 = 0x3086d221a7d46bcde86c90e49284eb15
b1 = 0xe4437ed6010e88286f547fa90abfe4c3
assert N(a1, -b1) == n_secp
print("PASS: Eisenstein norm multiplicativity (31/31) and exact secp256k1 N(a1, -b1) = n verified")

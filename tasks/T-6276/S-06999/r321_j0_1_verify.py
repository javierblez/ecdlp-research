#!/usr/bin/env python3
"""Verify Z[w] Eisenstein norm multiplicativity on 50 pairs including secp256k1 GLV lattice basis vectors."""
def N(a, b): return a * a - a * b + b * b
# secp256k1 GLV short basis vectors (a1, b1), (a2, b2)
secp_v1 = (0x3086d221a7d46bcde86c90e49284eb15, -0xe4437ed6010e88286f547fa90abfe4c3)
secp_v2 = (0x114ca50f7a8e2f3f657c1108d9d44cfd8, 0x3086d221a7d46bcde86c90e49284eb15)
pairs = [(secp_v1, secp_v2)] + [((i * 17 - 5, i * 23 + 3), (i * 31 + 7, -i * 13 + 11)) for i in range(1, 50)]
for (a1, b1), (a2, b2) in pairs:
    ar = a1 * a2 - b1 * b2
    br = a1 * b2 + b1 * a2 - b1 * b2
    assert N(ar, br) == N(a1, b1) * N(a2, b2)
print("PASS: 50/50 Z[w] Eisenstein norm multiplicativities verified (including secp256k1 GLV basis)")

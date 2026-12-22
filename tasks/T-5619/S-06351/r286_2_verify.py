#!/usr/bin/env python3
"""Verify 50/50 Bulletproofs IPA inner-product scalar folding identities mod n_secp."""
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
for i in range(1, 51):
    a1, a2 = (i * 1009 + 3) % n, (i * 2017 + 7) % n
    b1, b2 = (i * 3023 + 11) % n, (i * 4001 + 13) % n
    u = (i * 5003 + 17) % n
    v = pow(u, -1, n)
    lhs = ((u * a1 + v * a2) * (v * b1 + u * b2)) % n
    rhs = ((a1 * b1 + a2 * b2) + (u * u * a1 * b2) + (v * v * a2 * b1)) % n
    assert lhs == rhs
print("PASS: 50/50 Bulletproofs IPA scalar folding identities verified mod n_secp")

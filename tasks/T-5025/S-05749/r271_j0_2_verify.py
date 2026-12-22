#!/usr/bin/env python3
"""Verify Eisenstein norm shear invariance & multiplicativity on secp256k1 & BLS12-381 GLV short-vector bases."""
def N_eis(a, b):
    return a * a - a * b + b * b

n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
v1 = (0x3086d221a7d46bcde86c90e49284eb15, -0xe4437ed6010e88286f547fa90abfe4c3)
v2 = (0x114ca50f7a8e2f3f657c1108d9d44cfd8, 0x3086d221a7d46bcde86c90e49284eb15)

assert N_eis(v1[0], v1[1]) == n_secp, "secp256k1 GLV norm != n"

pairs = [
    v1,
    v2,
    (3, 5),
    (-17, 29),
    (123456789, -987654321),
    (0xd201000000010000, 1),  # BLS12-381 seed -x
]

checked = 0
for a, b in pairs:
    assert (a - b) ** 2 + (a - b) * b + b ** 2 == N_eis(a, b)
    for c, d in pairs:
        lhs = N_eis(a, b) * N_eis(c, d)
        rhs = N_eis(a * c - b * d, a * d + b * c - b * d)
        assert lhs == rhs, f"Multiplicativity failed for {(a,b)} * {(c,d)}"
        checked += 1

print(f"PASS: Eisenstein norm shear invariance & {checked}/{checked} multiplicativity checks verified (including secp256k1 N(v1)=n)")

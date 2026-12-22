#!/usr/bin/env python3
"""Verify 6-unit group norm=1 & [omega]-orbit norm invariance in Z[omega] including secp256k1 GLV vector."""
N = lambda a, b: a * a - a * b + b * b

units = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
for a, b in units:
    assert N(a, b) == 1

# Verify 6-element unit orbit preserves norm on secp256k1 GLV vector v1
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
a, b = 0x3086d221a7d46bcde86c90e49284eb15, -0xe4437ed6010e88286f547fa90abfe4c3
assert N(a, b) == n_secp
cur = (a, b)
for _ in range(6):
    cur = (-cur[1], cur[0] - cur[1])
    assert N(*cur) == n_secp
print("PASS: All 6 Eisenstein units (N=1) and 6-step [omega]-orbit norm invariance verified on secp256k1 GLV vector")

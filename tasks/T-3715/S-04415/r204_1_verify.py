#!/usr/bin/env python3
"""Self-contained verifier for R204.1: Montgomery batch inversion of 64 256-bit
secp256k1 field elements using 1 modular inversion + 3*(64-1) = 189 multiplications."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F

vals = [(i * 0x112233445566778899AABBCCDDEEFF + 7) % P for i in range(1, 65)]
# Prefix products
pref = [vals[0]]
muls = 0
for v in vals[1:]:
    pref.append((pref[-1] * v) % P)
    muls += 1
# Single inversion
inv_all = pow(pref[-1], -1, P)
invs = [0] * len(vals)
for i in range(len(vals) - 1, 0, -1):
    invs[i] = (inv_all * pref[i - 1]) % P
    inv_all = (inv_all * vals[i]) % P
    muls += 2
invs[0] = inv_all
assert muls == 3 * (len(vals) - 1)
for v, iv in zip(vals, invs):
    assert (v * iv) % P == 1

print(f"PASS: Montgomery batch inversion inverted 64/64 secp256k1 elements with 1 inv + {muls} muls.")

#!/usr/bin/env python3
"""Verify 25/25 100-element Montgomery batch inversions mod p_secp (1 inversion + 297 muls)."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
for trial in range(1, 26):
    xs = [(trial * 1000003 + i * 7919 + 1) % p for i in range(100)]
    pref = [1] * 100
    pref[0] = xs[0]
    for i in range(1, 100):
        pref[i] = (pref[i - 1] * xs[i]) % p
    inv_all = pow(pref[-1], -1, p)
    invs = [0] * 100
    for i in range(99, 0, -1):
        invs[i] = (pref[i - 1] * inv_all) % p
        inv_all = (inv_all * xs[i]) % p
    invs[0] = inv_all
    for x, ix in zip(xs, invs):
        assert (x * ix) % p == 1
print("PASS: 25/25 100-element Montgomery batch inversions verified mod p_secp")

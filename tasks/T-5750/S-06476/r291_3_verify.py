#!/usr/bin/env python3
"""Verify 25/25 256-way parallel Pollard-Rho Montgomery batch inversions mod p_secp."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
for trial in range(1, 26):
    xs = [(trial * 999983 + i * 65537 + 13) % p for i in range(256)]
    pref = [1] * 256
    pref[0] = xs[0]
    for i in range(1, 256):
        pref[i] = (pref[i - 1] * xs[i]) % p
    inv_all = pow(pref[-1], -1, p)
    invs = [0] * 256
    for i in range(255, 0, -1):
        invs[i] = (pref[i - 1] * inv_all) % p
        inv_all = (inv_all * xs[i]) % p
    invs[0] = inv_all
    for x, ix in zip(xs, invs):
        assert (x * ix) % p == 1
print("PASS: 25/25 256-way Montgomery batch inversions verified mod p_secp")

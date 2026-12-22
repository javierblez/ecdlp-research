#!/usr/bin/env python3
"""Verify 25/25 proactive zero-polynomial share refreshes preserve the secret a0."""
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
for i in range(1, 26):
    a0 = (i * 0x1010101 + 11) % n
    a1 = (i * 0x2020203 + 23) % n
    b1 = (i * 0x3030307 + 37) % n
    x1, x2 = i, i + 19
    s1p = ((a0 + a1 * x1) + b1 * x1) % n
    s2p = ((a0 + a1 * x2) + b1 * x2) % n
    assert ((x2 - x1) * a0) % n == (x2 * s1p - x1 * s2p) % n
print("PASS: 25/25 proactive zero-polynomial share refreshes verified")

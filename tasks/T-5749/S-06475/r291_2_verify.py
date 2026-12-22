#!/usr/bin/env python3
"""Verify 50/50 3-way Montgomery batch inversions mod p_secp."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
for i in range(1, 51):
    a, b, c = (i * 1009 + 3) % p, (i * 2017 + 7) % p, (i * 3023 + 11) % p
    inv_abc = pow((a * b * c) % p, -1, p)
    ia = (b * c * inv_abc) % p
    ib = (a * c * inv_abc) % p
    ic = (a * b * inv_abc) % p
    assert (a * ia) % p == 1 and (b * ib) % p == 1 and (c * ic) % p == 1
print("PASS: 50/50 3-way Montgomery batch inversions verified mod p_secp")

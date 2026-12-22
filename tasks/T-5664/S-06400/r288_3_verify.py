#!/usr/bin/env python3
"""Verify 25/25 exact Bézout CRT recombinations for Pohlig-Hellman coprime prime-power factors."""
m1, m2 = 101 ** 3, 103 ** 2
e1 = pow(m2, -1, m1)
e2 = (1 - e1 * m2) // m1
assert e1 * m2 + e2 * m1 == 1
for i in range(1, 26):
    k1 = (i * 1009 + 7) % m1
    k2 = (i * 2017 + 13) % m2
    k = (k1 * e1 * m2 + k2 * e2 * m1) % (m1 * m2)
    assert k % m1 == k1 and k % m2 == k2
print("PASS: 25/25 Pohlig-Hellman Bézout CRT recombinations verified")

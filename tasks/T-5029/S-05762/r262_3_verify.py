#!/usr/bin/env python3
"""Verify exact Bezout CRT reconstruction k - (k1*m2*v + k2*m1*u) == m1*m2*(q1*v + q2*u)."""
def egcd(a, b):
    if b == 0: return a, 1, 0
    g, x1, y1 = egcd(b, a % b)
    return g, y1, x1 - (a // b) * y1

pairs = [(128, 79), (243, 125), (1009, 1013), (65537, 1000003), (2**31 - 1, 2**61 - 1)]
checked = 0
for m1, m2 in pairs:
    g, u, v = egcd(m1, m2)
    assert g == 1 and m1 * u + m2 * v == 1
    for i in range(10):
        k = (i * 987654321 + 1234567) % (m1 * m2)
        q1, k1 = divmod(k, m1)
        q2, k2 = divmod(k, m2)
        lhs = k - (k1 * m2 * v + k2 * m1 * u)
        rhs = m1 * m2 * (q1 * v + q2 * u)
        assert lhs == rhs
        assert lhs % (m1 * m2) == 0
        checked += 1
print(f"PASS: {checked}/{checked} exact Bezout CRT reconstruction identities verified across 5 coprime modulus pairs")

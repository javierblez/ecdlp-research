#!/usr/bin/env python3
"""Verify BSGS AM-GM space-time lower bound 4*N <= (m + q)^2 across N = 2^10..2^32 and unbalanced (m, q)."""
import math

checked = 0
for bits in range(10, 34, 2):
    N = 1 << bits
    s = math.isqrt(N)
    for mult_num, mult_den in [(1, 8), (1, 4), (1, 2), (1, 1), (2, 1), (4, 1), (8, 1)]:
        m = max(1, (s * mult_num) // mult_den)
        q = (N + m - 1) // m
        assert m * q >= N
        assert (m + q) ** 2 >= 4 * N
        if m == s and s * s == N:
            assert (m + q) ** 2 == 4 * N
        checked += 1
print(f"PASS: {checked}/{checked} BSGS AM-GM space-time bound 4*N <= (m+q)^2 checks verified (exact equality at m=sqrt(N))")

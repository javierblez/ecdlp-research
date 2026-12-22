#!/usr/bin/env python3
"""Verify supersingular j=0 order #E(F_p) = p + 1 and MOV k=2 divisibility (p+1)|(p^2-1) across 10 primes p = 2 (mod 3)."""
def count_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

primes = [101, 107, 113, 131, 137, 149, 167, 173, 179, 191]
for p in primes:
    assert p % 3 == 2
    N = count_j0(p, 7)
    assert N == p + 1, f"p={p}: expected p+1, got {N}"
    assert (p + 1) * (p - 1) == p * p - 1
    assert (p * p - 1) % N == 0
print(f"PASS: Verified supersingular #E(F_p)=p+1 and MOV k=2 divisibility across {len(primes)}/{len(primes)} primes p = 2 (mod 3)")

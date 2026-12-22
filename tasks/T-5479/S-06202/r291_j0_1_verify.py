#!/usr/bin/env python3
"""Verify F_{p^2} norm multiplicativity & inversion on BLS12-381 and BN254 (beta = -1)."""
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
p_bn = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47

for name, p in [("BLS12-381", p_bls), ("BN254", p_bn)]:
    beta = (-1) % p
    N = lambda a, b: (a * a - beta * b * b) % p
    for k in range(1, 26):
        a1, b1 = (k * 1009 + 3) % p, (k * 2017 + 7) % p
        a2, b2 = (k * 3023 + 11) % p, (k * 4001 + 13) % p
        pr_a = (a1 * a2 + beta * b1 * b2) % p
        pr_b = (a1 * b2 + a2 * b1) % p
        assert (N(a1, b1) * N(a2, b2)) % p == N(pr_a, pr_b)
        invN = pow(N(a1, b1), -1, p)
        ia, ib = (a1 * invN) % p, (-b1 * invN) % p
        assert (a1 * ia + beta * b1 * ib) % p == 1 and (a1 * ib + b1 * ia) % p == 0
print("PASS: F_{p^2} norm multiplicativity & exact inversion verified on BLS12-381 (25/25) and BN254 (25/25)")

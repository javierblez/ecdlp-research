#!/usr/bin/env python3
"""Verify F_{p^2} cubing expansion (a + b*u)^3 under u^2 = beta on BLS12-381 and BN254."""
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
p_bn = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47

for name, p in [("BLS12-381", p_bls), ("BN254", p_bn)]:
    beta = (-1) % p
    def mul2(x, y):
        return ((x[0]*y[0] + beta*x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)
    for k in range(1, 26):
        a, b = (k * 1013 + 5) % p, (k * 2027 + 9) % p
        c_iter = mul2(mul2((a, b), (a, b)), (a, b))
        c_form = ((pow(a, 3, p) + 3 * a * b * b * beta) % p, (3 * a * a * b + pow(b, 3, p) * beta) % p)
        assert c_iter == c_form
print("PASS: F_{p^2} cubing expansion verified on BLS12-381 (25/25) and BN254 (25/25)")

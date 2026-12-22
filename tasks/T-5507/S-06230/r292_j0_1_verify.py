#!/usr/bin/env python3
"""Verify F_{p^6} = F_{p^2}[v]/(v^3 - xi) multiplication on BLS12-381 (xi = 1 + u) and BN254 (xi = 9 + u)."""
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
p_bn = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47

for name, p, xi in [("BLS12-381", p_bls, (1, 1)), ("BN254", p_bn, (9, 1))]:
    add2 = lambda x, y: ((x[0]+y[0])%p, (x[1]+y[1])%p)
    mul2 = lambda x, y: ((x[0]*y[0] - x[1]*y[1])%p, (x[0]*y[1] + x[1]*y[0])%p)
    def mul6(A, B):
        c0 = add2(mul2(A[0], B[0]), mul2(xi, add2(mul2(A[1], B[2]), mul2(A[2], B[1]))))
        c1 = add2(add2(mul2(A[0], B[1]), mul2(A[1], B[0])), mul2(xi, mul2(A[2], B[2])))
        c2 = add2(add2(mul2(A[0], B[2]), mul2(A[1], B[1])), mul2(A[2], B[0]))
        return (c0, c1, c2)
    for k in range(1, 26):
        A = (((k*17)%p, (k*19)%p), ((k*23)%p, (k*29)%p), ((k*31)%p, (k*37)%p))
        B = (((k*41)%p, (k*43)%p), ((k*47)%p, (k*53)%p), ((k*59)%p, (k*61)%p))
        C = (((k*67)%p, (k*71)%p), ((k*73)%p, (k*79)%p), ((k*83)%p, (k*89)%p))
        assert mul6(A, B) == mul6(B, A)
        assert mul6(mul6(A, B), C) == mul6(A, mul6(B, C))
print("PASS: F_{p^6} multiplication commutativity & associativity verified on BLS12-381 (25/25) and BN254 (25/25)")

#!/usr/bin/env python3
"""Verify F_{p^6} -> F_{p^2} cubic norm adjugate inversion identity on BLS12-381 & BN254."""
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
p_bn = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47

for name, p, xi in [("BLS12-381", p_bls, (1, 1)), ("BN254", p_bn, (9, 1))]:
    add2 = lambda x, y: ((x[0]+y[0])%p, (x[1]+y[1])%p)
    sub2 = lambda x, y: ((x[0]-y[0])%p, (x[1]-y[1])%p)
    mul2 = lambda x, y: ((x[0]*y[0] - x[1]*y[1])%p, (x[0]*y[1] + x[1]*y[0])%p)
    def inv2(x):
        d = pow((x[0]*x[0] + x[1]*x[1]) % p, -1, p)
        return ((x[0]*d)%p, (-x[1]*d)%p)
    def mul6(A, B):
        c0 = add2(mul2(A[0], B[0]), mul2(xi, add2(mul2(A[1], B[2]), mul2(A[2], B[1]))))
        c1 = add2(add2(mul2(A[0], B[1]), mul2(A[1], B[0])), mul2(xi, mul2(A[2], B[2])))
        c2 = add2(add2(mul2(A[0], B[2]), mul2(A[1], B[1])), mul2(A[2], B[0]))
        return (c0, c1, c2)
    for k in range(1, 26):
        a0 = ((k*17+3)%p, (k*19+5)%p)
        a1 = ((k*23+7)%p, (k*29+11)%p)
        a2 = ((k*31+13)%p, (k*37+17)%p)
        adj = (
            sub2(mul2(a0, a0), mul2(xi, mul2(a1, a2))),
            sub2(mul2(xi, mul2(a2, a2)), mul2(a0, a1)),
            sub2(mul2(a1, a1), mul2(a0, a2)),
        )
        prod = mul6((a0, a1, a2), adj)
        norm = sub2(add2(add2(mul2(a0, mul2(a0, a0)), mul2(xi, mul2(a1, mul2(a1, a1)))),
                         mul2(mul2(xi, xi), mul2(a2, mul2(a2, a2)))),
                    mul2((3, 0), mul2(xi, mul2(a0, mul2(a1, a2)))))
        assert prod == (norm, (0, 0), (0, 0))
        inorm = inv2(norm)
        invA = (mul2(adj[0], inorm), mul2(adj[1], inorm), mul2(adj[2], inorm))
        assert mul6((a0, a1, a2), invA) == ((1, 0), (0, 0), (0, 0))
print("PASS: F_{p^6} cubic norm & exact inversion verified on BLS12-381 (25/25) and BN254 (25/25)")

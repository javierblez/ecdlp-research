#!/usr/bin/env python3
"""Verify unitary subgroup inversion-by-conjugation & squaring closure in F_{p^12} on BLS12-381 & BN254."""
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
p_bn = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47

for name, p, xi in [("BLS12-381", p_bls, (1, 1)), ("BN254", p_bn, (9, 1))]:
    add2 = lambda x, y: ((x[0]+y[0])%p, (x[1]+y[1])%p)
    sub2 = lambda x, y: ((x[0]-y[0])%p, (x[1]-y[1])%p)
    mul2 = lambda x, y: ((x[0]*y[0] - x[1]*y[1])%p, (x[0]*y[1] + x[1]*y[0])%p)
    def inv2(x):
        d = pow((x[0]*x[0] + x[1]*x[1]) % p, -1, p)
        return ((x[0]*d)%p, (-x[1]*d)%p)
    add6 = lambda A, B: tuple(add2(A[i], B[i]) for i in range(3))
    sub6 = lambda A, B: tuple(sub2(A[i], B[i]) for i in range(3))
    neg6 = lambda A: tuple(((-A[i][0])%p, (-A[i][1])%p) for i in range(3))
    def mul6(A, B):
        c0 = add2(mul2(A[0], B[0]), mul2(xi, add2(mul2(A[1], B[2]), mul2(A[2], B[1]))))
        c1 = add2(add2(mul2(A[0], B[1]), mul2(A[1], B[0])), mul2(xi, mul2(A[2], B[2])))
        c2 = add2(add2(mul2(A[0], B[2]), mul2(A[1], B[1])), mul2(A[2], B[0]))
        return (c0, c1, c2)
    def inv6(A):
        a0, a1, a2 = A
        adj = (sub2(mul2(a0, a0), mul2(xi, mul2(a1, a2))),
               sub2(mul2(xi, mul2(a2, a2)), mul2(a0, a1)),
               sub2(mul2(a1, a1), mul2(a0, a2)))
        norm = sub2(add2(add2(mul2(a0, mul2(a0, a0)), mul2(xi, mul2(a1, mul2(a1, a1)))),
                         mul2(mul2(xi, xi), mul2(a2, mul2(a2, a2)))),
                    mul2((3, 0), mul2(xi, mul2(a0, mul2(a1, a2)))))
        inorm = inv2(norm)
        return tuple(mul2(adj[i], inorm) for i in range(3))
    mul_v = lambda A: (mul2(xi, A[2]), A[0], A[1])
    mul12 = lambda X, Y: (add6(mul6(X[0], Y[0]), mul_v(mul6(X[1], Y[1]))), add6(mul6(X[0], Y[1]), mul6(X[1], Y[0])))
    one12 = (((1, 0), (0, 0), (0, 0)), ((0, 0), (0, 0), (0, 0)))
    for k in range(1, 26):
        A = (((k*13+2)%p, (k*17+3)%p), ((k*19+5)%p, (k*23+7)%p), ((k*29+11)%p, (k*31+13)%p))
        B = (((k*37+17)%p, (k*41+19)%p), ((k*43+23)%p, (k*47+29)%p), ((k*53+31)%p, (k*59+37)%p))
        denom_inv = inv6(sub6(mul6(A, A), mul_v(mul6(B, B))))
        sq_num = mul12((A, neg6(B)), (A, neg6(B)))
        u = (mul6(sq_num[0], denom_inv), mul6(sq_num[1], denom_inv))
        u_bar = (u[0], neg6(u[1]))
        assert mul12(u, u_bar) == one12
        assert mul12(mul12(u, u), mul12(u_bar, u_bar)) == one12
print("PASS: F_{p^12} unitary inversion-by-conjugation & squaring closure verified on BLS12-381 (25/25) and BN254 (25/25)")

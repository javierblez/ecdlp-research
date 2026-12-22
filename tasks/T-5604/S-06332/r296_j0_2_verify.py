#!/usr/bin/env python3
"""Verify G_2 untwist doubling tangent slope scaling & x3 equivariance in F_{p^12} on BN254 & BLS12-381."""
p_bn = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

for name, p, xi in [("BN254", p_bn, (9, 1)), ("BLS12-381", p_bls, (1, 1))]:
    add2 = lambda x, y: ((x[0]+y[0])%p, (x[1]+y[1])%p)
    sub2 = lambda x, y: ((x[0]-y[0])%p, (x[1]-y[1])%p)
    mul2 = lambda x, y: ((x[0]*y[0] - x[1]*y[1])%p, (x[0]*y[1] + x[1]*y[0])%p)
    def inv2(x):
        d = pow((x[0]*x[0] + x[1]*x[1]) % p, -1, p)
        return ((x[0]*d)%p, (-x[1]*d)%p)
    add6 = lambda A, B: tuple(add2(A[i], B[i]) for i in range(3))
    sub6 = lambda A, B: tuple(sub2(A[i], B[i]) for i in range(3))
    def mul6(A, B):
        c0 = add2(mul2(A[0], B[0]), mul2(xi, add2(mul2(A[1], B[2]), mul2(A[2], B[1]))))
        c1 = add2(add2(mul2(A[0], B[1]), mul2(A[1], B[0])), mul2(xi, mul2(A[2], B[2])))
        c2 = add2(add2(mul2(A[0], B[2]), mul2(A[1], B[1])), mul2(A[2], B[0]))
        return (c0, c1, c2)
    mul_v = lambda A: (mul2(xi, A[2]), A[0], A[1])
    mul12 = lambda X, Y: (add6(mul6(X[0], Y[0]), mul_v(mul6(X[1], Y[1]))), add6(mul6(X[0], Y[1]), mul6(X[1], Y[0])))
    sub12 = lambda X, Y: (sub6(X[0], Y[0]), sub6(X[1], Y[1]))
    zero2, one2 = (0, 0), (1, 0)
    zero6 = (zero2, zero2, zero2)
    emb = lambda a: ((a, zero2, zero2), zero6)
    w = (zero6, (one2, zero2, zero2))
    w2 = mul12(w, w)
    w3 = mul12(w2, w)
    for k in range(1, 21):
        xp = ((k*13+2)%p, (k*17+4)%p)
        yp = ((k*19+6)%p, (k*23+8)%p)
        lam = mul2(mul2((3, 0), mul2(xp, xp)), inv2(mul2((2, 0), yp)))
        X = mul12(emb(xp), w2)
        Y = mul12(emb(yp), w3)
        L = mul12(emb(lam), w)
        assert mul12(emb((2, 0)), mul12(Y, L)) == mul12(emb((3, 0)), mul12(X, X))
        x3p = sub2(mul2(lam, lam), mul2((2, 0), xp))
        assert sub12(mul12(L, L), mul12(emb((2, 0)), X)) == mul12(w2, emb(x3p))
print("PASS: G_2 untwist doubling slope & x3 equivariance verified on BN254 (20/20) and BLS12-381 (20/20)")

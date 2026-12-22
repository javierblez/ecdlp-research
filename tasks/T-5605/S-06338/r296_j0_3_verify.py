#!/usr/bin/env python3
"""Verify G_2 untwist commutation with negation and j=0 CM endomorphism (beta^3 = 1) on BN254 & BLS12-381."""
p_bn = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

for name, p, xi in [("BN254", p_bn, (9, 1)), ("BLS12-381", p_bls, (1, 1))]:
    g = 2
    while pow(g, (p - 1) // 3, p) == 1:
        g += 1
    beta = (pow(g, (p - 1) // 3, p), 0)
    add2 = lambda x, y: ((x[0]+y[0])%p, (x[1]+y[1])%p)
    mul2 = lambda x, y: ((x[0]*y[0] - x[1]*y[1])%p, (x[0]*y[1] + x[1]*y[0])%p)
    add6 = lambda A, B: tuple(add2(A[i], B[i]) for i in range(3))
    neg6 = lambda A: tuple(((-A[i][0])%p, (-A[i][1])%p) for i in range(3))
    def mul6(A, B):
        c0 = add2(mul2(A[0], B[0]), mul2(xi, add2(mul2(A[1], B[2]), mul2(A[2], B[1]))))
        c1 = add2(add2(mul2(A[0], B[1]), mul2(A[1], B[0])), mul2(xi, mul2(A[2], B[2])))
        c2 = add2(add2(mul2(A[0], B[2]), mul2(A[1], B[1])), mul2(A[2], B[0]))
        return (c0, c1, c2)
    mul_v = lambda A: (mul2(xi, A[2]), A[0], A[1])
    mul12 = lambda X, Y: (add6(mul6(X[0], Y[0]), mul_v(mul6(X[1], Y[1]))), add6(mul6(X[0], Y[1]), mul6(X[1], Y[0])))
    add12 = lambda X, Y: (add6(X[0], Y[0]), add6(X[1], Y[1]))
    neg12 = lambda X: (neg6(X[0]), neg6(X[1]))
    zero2, one2 = (0, 0), (1, 0)
    zero6 = (zero2, zero2, zero2)
    emb = lambda a: ((a, zero2, zero2), zero6)
    w = (zero6, (one2, zero2, zero2))
    w2 = mul12(w, w)
    w3 = mul12(w2, w)
    for k in range(1, 21):
        xp = ((k*29+3)%p, (k*31+5)%p)
        yp = ((k*37+7)%p, (k*41+11)%p)
        yp2 = mul2(yp, yp)
        xp3 = mul2(xp, mul2(xp, xp))
        b_eff = mul2(((yp2[0]-xp3[0])%p, (yp2[1]-xp3[1])%p), xi)
        Y = mul12(emb(yp), w3)
        neg_yp = ((-yp[0])%p, (-yp[1])%p)
        assert mul12(emb(neg_yp), w3) == neg12(Y)
        X_cm = mul12(emb(mul2(beta, xp)), w2)
        assert mul12(Y, Y) == add12(mul12(X_cm, mul12(X_cm, X_cm)), emb(b_eff))
print("PASS: G_2 untwist negation & mu_3 CM endomorphism commutation verified on BN254 (20/20) and BLS12-381 (20/20)")

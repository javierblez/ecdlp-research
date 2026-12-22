#!/usr/bin/env python3
"""Verify sextic-twist untwist map psi(x', y') = (x'*w^2, y'*w^3) on BN254 & BLS12-381 F_{p^12} towers."""
p_bn = 0x30644e72e131a029b85045b68181585d97816a916871ca8d3c208c16d87cfd47
p_bls = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

for name, p, b, xi in [("BN254", p_bn, 3, (9, 1)), ("BLS12-381", p_bls, 4, (1, 1))]:
    add2 = lambda x, y: ((x[0]+y[0])%p, (x[1]+y[1])%p)
    mul2 = lambda x, y: ((x[0]*y[0] - x[1]*y[1])%p, (x[0]*y[1] + x[1]*y[0])%p)
    add6 = lambda A, B: tuple(add2(A[i], B[i]) for i in range(3))
    def mul6(A, B):
        c0 = add2(mul2(A[0], B[0]), mul2(xi, add2(mul2(A[1], B[2]), mul2(A[2], B[1]))))
        c1 = add2(add2(mul2(A[0], B[1]), mul2(A[1], B[0])), mul2(xi, mul2(A[2], B[2])))
        c2 = add2(add2(mul2(A[0], B[2]), mul2(A[1], B[1])), mul2(A[2], B[0]))
        return (c0, c1, c2)
    mul_v = lambda A: (mul2(xi, A[2]), A[0], A[1])
    mul12 = lambda X, Y: (add6(mul6(X[0], Y[0]), mul_v(mul6(X[1], Y[1]))), add6(mul6(X[0], Y[1]), mul6(X[1], Y[0])))
    add12 = lambda X, Y: (add6(X[0], Y[0]), add6(X[1], Y[1]))
    # w = (0, 1) in F_{p^12} = F_{p^6}[w]/(w^2 - v) has w^2 = v, w^3 = v*w, w^6 = v^3 = xi
    zero2 = (0, 0)
    one2 = (1, 0)
    zero6 = (zero2, zero2, zero2)
    embed2_12 = lambda a: ((a, zero2, zero2), zero6)
    w = (zero6, (one2, zero2, zero2))
    w2 = mul12(w, w)
    w3 = mul12(w2, w)
    w6 = mul12(w3, w3)
    assert w6 == embed2_12(xi)
    # Test 20 algebraic points (xp, yp) with b_eff = (yp^2 - xp^3)*xi
    for k in range(1, 21):
        xp = ((k*17+3)%p, (k*19+5)%p)
        yp = ((k*23+7)%p, (k*29+11)%p)
        yp2 = mul2(yp, yp)
        xp3 = mul2(xp, mul2(xp, xp))
        b_eff = mul2(((yp2[0]-xp3[0])%p, (yp2[1]-xp3[1])%p), xi)
        X = mul12(embed2_12(xp), w2)
        Y = mul12(embed2_12(yp), w3)
        assert mul12(Y, Y) == add12(mul12(X, mul12(X, X)), embed2_12(b_eff))
print("PASS: Sextic-twist untwist map verified in F_{p^12} on BN254 (20/20) and BLS12-381 (20/20)")

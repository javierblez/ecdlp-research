#!/usr/bin/env python3
"""Verify midpoint centering Q_mid = Q' - w_half*P = s*P and negation-map symmetry -Q_mid = (-s)*P on secp256k1."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def ec_neg(P):
    return None if P is None else (P[0], (-P[1]) % p)

def ec_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P):
    if k < 0: return ec_mul(-k, ec_neg(P))
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R

w_half = 1 << 16
w_half_G = ec_mul(w_half, G)
for i, s in enumerate([-65000, -12345, -1, 0, 1, 777, 12345, 65000, -31415, 27182]):
    delta = w_half + s
    Qp = ec_mul(delta, G)
    Q_mid = ec_add(Qp, ec_neg(w_half_G))
    assert Q_mid == ec_mul(s, G), f"Q_mid != s*G for s={s}"
    assert ec_neg(Q_mid) == ec_mul(-s, G), f"-Q_mid != (-s)*G for s={s}"
    if Q_mid is not None:
        assert Q_mid[0] == ec_neg(Q_mid)[0], "x-coordinate negation symmetry failed"
print("PASS: 10/10 midpoint centering & negation-map symmetry checks verified on secp256k1")

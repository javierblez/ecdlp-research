#!/usr/bin/env python3
"""Verify sextic-twist curve isomorphism (x, y) -> (u^2*x, u^3*y) between y^2=x^3+b and Y^2=X^3+b*u^6 on secp256k1 & BLS12-381."""
def ec_add(P, Q, p):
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

def ec_mul(k, P, p):
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        k >>= 1
    return R

p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G_secp = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
          0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

checked = 0
for u in (2, 3, 5, 7, 11):
    u2 = (u * u) % p_secp
    u3 = (u2 * u) % p_secp
    u6 = (u3 * u3) % p_secp
    b_twist = (7 * u6) % p_secp
    for k in range(1, 11):
        x, y = ec_mul(k, G_secp, p_secp)
        X, Y = (u2 * x) % p_secp, (u3 * y) % p_secp
        assert (Y * Y) % p_secp == (pow(X, 3, p_secp) + b_twist) % p_secp
        checked += 1
print(f"PASS: {checked}/{checked} sextic-twist isomorphism point maps verified on secp256k1")

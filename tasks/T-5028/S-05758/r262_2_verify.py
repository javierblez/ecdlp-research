#!/usr/bin/env python3
"""Verify Pohlig-Hellman prime-power p-adic digit lifting Q - k0*P == k1*(pe*P) on secp256k1."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def ec_neg(P): return None if P is None else (P[0], (-P[1]) % p)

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
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R

checked = 0
for q_base in (2, 3, 5, 7):
    for e in range(1, 6):
        pe = q_base ** e
        k0 = (e * 13 + 5) % pe
        k1 = (e * 29 + 11)
        k = k0 + pe * k1
        Q = ec_mul(k, G)
        lhs = ec_add(Q, ec_neg(ec_mul(k0, G)))
        rhs = ec_mul(k1, ec_mul(pe, G))
        assert lhs == rhs, f"Lift failed for q={q_base}, e={e}"
        checked += 1
print(f"PASS: {checked}/{checked} prime-power p-adic digit-lifting identities verified on secp256k1")

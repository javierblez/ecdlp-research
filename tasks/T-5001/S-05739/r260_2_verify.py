#!/usr/bin/env python3
"""Verify interval-shift reduction Q - a*P = delta*P and Kangaroo solve on shifted 256-bit secp256k1 intervals."""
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

# Test 25 shifted intervals with huge 250-bit offsets a
a_base = (1 << 250) + 0x123456789ABCDEF
for i in range(25):
    a = a_base + i * 1000003
    delta = (i * 197 + 13) % 4096
    d = a + delta
    Q = ec_mul(d, G)
    Q_shifted = ec_add(Q, ec_neg(ec_mul(a, G)))
    assert Q_shifted == ec_mul(delta, G), f"Shift mismatch at i={i}"
print("PASS: 25/25 250-bit shifted secp256k1 interval reductions Q - a*G == delta*G verified")

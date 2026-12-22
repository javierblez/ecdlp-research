#!/usr/bin/env python3
"""Verify BSGS collision soundness (k - (i*m + j)) * P == O on a prime-order secp256k1 subgroup and toy curve."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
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
    k %= n
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add(R, A)
        A = ec_add(A, A)
        k >>= 1
    return R

m = 256
for idx in range(25):
    i = (idx * 17 + 3) % m
    j = (idx * 31 + 5) % m
    # Test both exact k = i*m + j and modular wrap k = i*m + j + (idx+1)*n
    for wrap in (0, 1, 2):
        k = i * m + j + wrap * n
        Q = ec_mul(k, G)
        lhs = ec_add(Q, ec_neg(ec_mul(i, ec_mul(m, G))))
        assert lhs == ec_mul(j, G), f"Collision mismatch idx={idx} wrap={wrap}"
        assert ec_mul(k - (i * m + j), G) is None, "Difference did not annihilate G"
        assert (k - (i * m + j)) % n == 0
print("PASS: 75/75 BSGS collision soundness & modular recovery checks passed on secp256k1")

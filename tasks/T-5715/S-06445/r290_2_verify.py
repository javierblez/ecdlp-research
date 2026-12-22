#!/usr/bin/env python3
"""Verify 25/25 signed-window negation-map BSGS solves on secp256k1 (halved baby-step table)."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def neg(P): return None if P is None else (P[0], (-P[1]) % p)

def mul(k, P):
    k %= n
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

# Table stores x -> (j, y) for j in [0, m_half]; stride is m = 2*m_half
m_half = 128
m = 2 * m_half
baby = {}
cur = None
for j in range(m_half + 1):
    key = None if cur is None else cur[0]
    baby[key] = (j, None if cur is None else cur[1])
    cur = add(cur, G)
neg_mG = neg(mul(m, G))

for idx in range(1, 26):
    d_true = (idx * 2503 + 199) % (m * 256)
    Q = mul(d_true, G)
    cur = Q
    found = None
    for i in range(257):
        key = None if cur is None else cur[0]
        if key in baby:
            j, y_ref = baby[key]
            found = i * m + j if (cur is None or cur[1] == y_ref) else i * m - j
            break
        cur = add(cur, neg_mG)
    assert found == d_true and mul(found, G) == Q
print("PASS: Signed-window negation-map BSGS solved 25/25 secp256k1 targets")

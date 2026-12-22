#!/usr/bin/env python3
"""Exact Baby-Step Giant-Step (BSGS) ECDLP solver on 25 secp256k1 18-bit instances + giant-baby match check."""
import math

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

N = 1 << 18
m = math.isqrt(N)
assert m * m == N

# Build baby-step table {j*G: j} for 0 <= j < m
baby = {}
cur = None
for j in range(m):
    baby[cur] = j
    cur = ec_add(cur, G)
neg_mG = ec_neg(cur)  # -m*G

solved = 0
for idx in range(25):
    k_true = (idx * 10429 + 1337) % N
    Q = ec_mul(k_true, G)
    gamma = Q
    found = None
    for i in range(m):
        if gamma in baby:
            j = baby[gamma]
            found = i * m + j
            assert ec_add(Q, ec_mul(-i, ec_mul(m, G))) == ec_mul(j, G)
            break
        gamma = ec_add(gamma, neg_mG)
    assert found == k_true, f"BSGS failed at idx={idx}: got {found}, want {k_true}"
    solved += 1

print(f"PASS: BSGS solved {solved}/25 18-bit secp256k1 ECDLP instances (m={m}, m+q={2*m}, (m+q)^2={4*N} >= 4*N)")

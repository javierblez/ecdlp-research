#!/usr/bin/env python3
"""Verify 200-step r-adding & doubling Pollard walk trajectory invariant R_t == a_t*G + b_t*Q on secp256k1."""
import hashlib

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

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

def h256(tag): return int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big") % n

d = h256("walk-secret")
Q = ec_mul(d, G)
steps = [(h256(f"u-{j}"), h256(f"v-{j}")) for j in range(16)]
step_pts = [ec_add(ec_mul(u, G), ec_mul(v, Q)) for u, v in steps]

a, b = 1, 0
R = G
for t in range(200):
    if t % 5 == 0:
        R = ec_add(R, R)
        a, b = (2 * a) % n, (2 * b) % n
    else:
        idx = R[0] & 15
        u, v = steps[idx]
        R = ec_add(R, step_pts[idx])
        a, b = (a + u) % n, (b + v) % n
assert R == ec_add(ec_mul(a, G), ec_mul(b, Q))
print("PASS: 200-step secp256k1 Pollard r-adding & doubling walk trajectory invariant verified")

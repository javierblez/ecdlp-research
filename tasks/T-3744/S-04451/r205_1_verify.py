#!/usr/bin/env python3
"""Self-contained verifier for R205.1: verifies 2-of-5 Shamir/FROST threshold
secret sharing & EC public-key reconstruction on 256-bit secp256k1 across all 10 pairs."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def ec_add(U, V):
    if U is None: return V
    if V is None: return U
    x1, y1 = U; x2, y2 = V
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)

def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

G = (GX, GY)
a0 = 0x112233445566778899AABBCCDDEEFF0123456789ABCDEF % N
a1 = 0xFEDCBA98765432100123456789ABCDEF11223344556677 % N
Y_pub = ec_mul(a0, G)
shares = [(i, (a0 + a1 * i) % N) for i in range(1, 6)]
pub_shares = [(i, ec_mul(s, G)) for i, s in shares]

pairs = 0
for idx1 in range(5):
    for idx2 in range(idx1 + 1, 5):
        x1, s1 = shares[idx1]; x2, s2 = shares[idx2]
        l1 = (x2 * pow(x2 - x1, -1, N)) % N
        l2 = ((-x1) * pow(x2 - x1, -1, N)) % N
        assert (l1 * s1 + l2 * s2) % N == a0
        rec_pub = ec_add(ec_mul(l1, pub_shares[idx1][1]), ec_mul(l2, pub_shares[idx2][1]))
        assert rec_pub == Y_pub
        pairs += 1

print(f"PASS: 2-of-5 Shamir/FROST Lagrange secret & EC public-key reconstruction verified on {pairs}/{pairs} pairs.")

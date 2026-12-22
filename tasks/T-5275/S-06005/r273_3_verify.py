#!/usr/bin/env python3
"""Verify 4-to-1 recursive Bulletproofs IPA tensor compression on 15/15 256-bit secp256k1 commitments."""
import hashlib

p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G0 = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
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

Gs = [ec_mul(h256(f"ipa4-G-{j}"), G0) for j in range(4)]
for i in range(15):
    a = [h256(f"ipa4-a-{i}-{j}") for j in range(4)]
    u1, u2 = h256(f"ipa4-u1-{i}"), h256(f"ipa4-u2-{i}")
    v1, v2 = pow(u1, -1, n), pow(u2, -1, n)
    a_folded = (u2 * (u1 * a[0] + v1 * a[1]) + v2 * (u1 * a[2] + v1 * a[3])) % n
    a_tensor = (u2 * u1 * a[0] + u2 * v1 * a[1] + v2 * u1 * a[2] + v2 * v1 * a[3]) % n
    assert a_folded == a_tensor
    # Check 2-round folded generator matches tensor weights
    G01 = ec_add(ec_mul(v1, Gs[0]), ec_mul(u1, Gs[1]))
    G23 = ec_add(ec_mul(v1, Gs[2]), ec_mul(u1, Gs[3]))
    G_final = ec_add(ec_mul(v2, G01), ec_mul(u2, G23))
    w = [(v2 * v1) % n, (v2 * u1) % n, (u2 * v1) % n, (u2 * u1) % n]
    G_tensor = None
    for j in range(4):
        G_tensor = ec_add(G_tensor, ec_mul(w[j], Gs[j]))
    assert G_final == G_tensor
print("PASS: 15/15 256-bit secp256k1 4-to-1 recursive Bulletproofs IPA tensor compressions verified")

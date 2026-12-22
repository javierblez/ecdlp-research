#!/usr/bin/env python3
"""Self-contained verifier for R222: recovers 20/20 256-bit secp256k1 ECDSA private
keys from both exact nonce reuse and affine-related nonces k2 = a*k1 + b (mod n)."""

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
for i in range(1, 21):
    d = (i * 0x1111222233334444 + 7) % N
    k = (i * 0x5555666677778888 + 13) % N
    z1 = (i * 0x9999AAAABBBBCCCC + 3) % N
    z2 = (i * 0xDDDDEEEEFFFF0001 + 5) % N
    r = ec_mul(k, G)[0] % N
    s1 = (pow(k, -1, N) * (z1 + r * d)) % N
    s2 = (pow(k, -1, N) * (z2 + r * d)) % N
    k_rec = ((z1 - z2) * pow((s1 - s2) % N, -1, N)) % N
    d_rec = ((s2 * z1 - s1 * z2) * pow((r * (s1 - s2)) % N, -1, N)) % N
    assert k_rec == k and d_rec == d
    # Also affine-related nonces k2 = a*k1 + b
    a = 3 * i + 1; b = 5 * i + 2
    k2 = (a * k + b) % N
    r2 = ec_mul(k2, G)[0] % N
    s2_aff = (pow(k2, -1, N) * (z2 + r2 * d)) % N
    d_aff = ((s2_aff * (a * z1 + b * s1) - s1 * z2) * pow((s1 * r2 - a * s2_aff * r) % N, -1, N)) % N
    assert d_aff == d

print("PASS: Recovered 20/20 256-bit secp256k1 ECDSA private keys from nonce reuse & affine nonces.")

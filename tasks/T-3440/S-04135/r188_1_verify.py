#!/usr/bin/env python3
"""Self-contained verifier for R188.1: Chaum-Pedersen DLEQ completeness on 20
256-bit secp256k1 instances."""

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

def ec_add(A, B):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % P == 0: return None
        lam = (3 * x1 * x1) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)

def ec_mul(k, pt):
    res = None; cur = pt; k %= N
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res

G = (GX, GY)
H = ec_mul(0xDEADBEEFCAFEBABE123456789ABCDEF, G)

for i in range(1, 21):
    x = (i * 0x102030405060708090A0B0C0D0E0F + 13) % N
    r = (i * 0x99887766554433221100AABBCCDDEE + 37) % N
    c = (i * 0x5555AAAA3333CCCC1111EEEE77779999 + 5) % N
    Y, Z = ec_mul(x, G), ec_mul(x, H)
    A, B = ec_mul(r, G), ec_mul(r, H)
    s = (r + c * x) % N
    assert ec_mul(s, G) == ec_add(A, ec_mul(c, Y))
    assert ec_mul(s, H) == ec_add(B, ec_mul(c, Z))

print("PASS: Chaum-Pedersen DLEQ completeness verified on 20/20 256-bit secp256k1 instances.")

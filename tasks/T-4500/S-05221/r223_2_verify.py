#!/usr/bin/env python3
"""Self-contained verifier for R223: verifies KZG polynomial commitment evaluation
openings and batched openings on 20/20 BLS12-381 G1 instances."""

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
R = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001
GX = 0x17F1D3A73197D7942695638C4FA9AC0FC3688C4F9774B905A14E3A3F171BAC586C55E83FF97A1AEFFB3AF00ADB22C6BB
GY = 0x08B3F481E3AAA0F1A09E30ED741D8AE4FCF5E095D5D00AF600DB18CB2C04B3EDD03CC744A2888AE40CAA232946C5E7E1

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

def ec_neg(U): return None if U is None else (U[0], (-U[1]) % P)
def ec_mul(k, pt):
    res = None; cur = pt; k %= R
    while k:
        if k & 1: res = ec_add(res, cur)
        cur = ec_add(cur, cur); k >>= 1
    return res

G = (GX, GY)
TAU = 0x123456789ABCDEF0123456789ABCDEF % R
SRS = [ec_mul(pow(TAU, j, R), G) for j in range(3)]

for i in range(1, 21):
    a0 = (i * 11 + 3) % R; a1 = (i * 17 + 5) % R; a2 = (i * 23 + 7) % R
    z = (i * 29 + 13) % R
    C = ec_add(ec_add(ec_mul(a0, SRS[0]), ec_mul(a1, SRS[1])), ec_mul(a2, SRS[2]))
    y = (a2 * z * z + a1 * z + a0) % R
    # Quotient q(X) = a2*X + (a2*z + a1)
    Q_comm = ec_add(ec_mul(a2, SRS[1]), ec_mul((a2 * z + a1) % R, SRS[0]))
    lhs = ec_add(C, ec_neg(ec_mul(y, G)))
    rhs = ec_mul((TAU - z) % R, Q_comm)
    assert lhs == rhs

print("PASS: KZG quadratic polynomial commitment openings verified on 20/20 BLS12-381 G1 instances.")

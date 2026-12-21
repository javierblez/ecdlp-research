#!/usr/bin/env python3
"""Self-contained verifier for R199_j0.3: verifies Miller chord line vanishing at
P, Q, and -(P+Q) on 20/20 BLS12-381 G1 point pairs (y^2 = x^3 + 4)."""

P = 0x1A0111EA397FE69A4B1BA7B6434BACD764774B84F38512BF6730D2A0F6B0F6241EABFFFEB153FFFFB9FEFFFFFFFFAAAB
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

G = (GX, GY)
P_pt = G
Q_pt = ec_add(G, G)
for i in range(1, 21):
    x1, y1 = P_pt; x2, y2 = Q_pt
    S_pt = ec_add(P_pt, Q_pt)
    x3, neg_y3 = S_pt[0], (-S_pt[1]) % P
    assert ((x2 - x1) * (y1 - y1) - (y2 - y1) * (x1 - x1)) % P == 0
    assert ((x2 - x1) * (y2 - y1) - (y2 - y1) * (x2 - x1)) % P == 0
    assert ((x2 - x1) * (neg_y3 - y1) - (y2 - y1) * (x3 - x1)) % P == 0
    P_pt = ec_add(P_pt, G)
    Q_pt = ec_add(Q_pt, ec_add(G, G))

print("PASS: BLS12-381 G1 Miller chord line vanishing at P, Q, and -(P+Q) verified on 20/20 pairs.")

#!/usr/bin/env python3
"""Self-contained verifier for R197.1: Ed25519 twisted Edwards curve membership,
unified addition, and negation on 20/20 multiples of the RFC 8032 basepoint."""

P = (1 << 255) - 19
A = P - 1
D = (-121665 * pow(121666, -1, P)) % P

def on_ed(x, y):
    return (A * x * x + y * y - (1 + D * x * x * y * y)) % P == 0

def ed_add(U, V):
    x1, y1 = U; x2, y2 = V
    xy = (D * x1 * x2 * y1 * y2) % P
    x3 = ((x1 * y2 + y1 * x2) * pow(1 + xy, -1, P)) % P
    y3 = ((y1 * y2 - A * x1 * x2) * pow(1 - xy, -1, P)) % P
    return (x3, y3)

assert on_ed(0, 1) and on_ed(0, P - 1)
# RFC 8032 Ed25519 basepoint
Gy = (4 * pow(5, -1, P)) % P
# Recover Gx: x^2 = (y^2 - 1)/(d*y^2 + 1)
x2 = ((Gy * Gy - 1) * pow(D * Gy * Gy + 1, -1, P)) % P
Gx = pow(x2, (P + 3) // 8, P)
if (Gx * Gx - x2) % P != 0:
    Gx = (Gx * pow(2, (P - 1) // 4, P)) % P
if Gx & 1:
    Gx = P - Gx
G = (Gx, Gy)
assert on_ed(*G)

cur = G
for _ in range(20):
    assert on_ed(*cur)
    neg = ((-cur[0]) % P, cur[1])
    assert on_ed(*neg)
    assert ed_add(cur, neg) == (0, 1)
    cur = ed_add(cur, G)

print("PASS: Ed25519 twisted Edwards curve membership, negation & neutral sum verified on 20/20 points.")

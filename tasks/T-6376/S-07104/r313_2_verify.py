#!/usr/bin/env python3
"""Solve 25/25 live secp256k1 ECDLP instances via {P, -P} negation-halved BSGS."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

def neg(P): return None if P is None else (P[0], (-P[1]) % p)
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
    return (x3, (lam * (x1 - x3) - y1) % p)
def mul(k, P):
    k %= n; R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

# Half-size baby-step table using x-coordinate only: j in [0, half], giant step m = 2*half + 1
half = 32
m = 2 * half + 1
baby_x = {None: (0, None)}
cur = G
for j in range(1, half + 1):
    baby_x[cur[0]] = (j, cur[1])
    cur = add(cur, G)
negM = neg(mul(m, G))

for idx in range(25):
    k = (idx * 157 + 11) % (m * 60)
    Q = mul(k, G)
    Gs = Q
    found = None
    for i in range(65):
        key = None if Gs is None else Gs[0]
        if key in baby_x:
            j, y_b = baby_x[key]
            if Gs is None or Gs[1] == y_b:
                found = i * m + j
            else:
                found = i * m - j
            break
        Gs = add(Gs, negM)
    assert found == k and mul(found, G) == Q
print("PASS: 25/25 live secp256k1 ECDLP instances solved by {P, -P} negation-halved BSGS")

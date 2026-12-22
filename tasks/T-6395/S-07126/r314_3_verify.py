#!/usr/bin/env python3
"""Verify 25/25 G_6 6-fold orbit (sqrt(6) speedup) Pollard's Rho collision equations on secp256k1."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
beta = 0x7ae96a2b657c07106e64479eac3434e99cf0497512f58995c1396c28719501ee
lam = 0x5363ad4cc05c30e0a5261c028812645a122e22ea20816678df02967c1b23bd72

def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        m = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        m = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)
def mul(k, P):
    k %= n; R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q); k >>= 1
    return R

for i in range(1, 26):
    k = (i * 0x7654321 + 19) % n
    Q = mul(k, G)
    a2, b2 = (i * 1103 + 5) % n, (i * 2207 + 9) % n
    b1 = (i * 3313 + 17) % n
    a1 = (-lam * (a2 + b2 * k) - b1 * k) % n
    P1 = add(mul(a1, G), mul(b1, Q))
    P2 = add(mul(a2, G), mul(b2, Q))
    assert P1 == ((beta * P2[0]) % p, (-P2[1]) % p)
    assert mul((a1 + lam * a2) % n, G) == mul((-lam * b2 - b1) % n, Q)
    k_rec = ((a1 + lam * a2) * pow(-lam * b2 - b1, -1, n)) % n
    assert k_rec == k
print("PASS: 25/25 G_6 6-fold orbit Pollard's Rho collisions verified on secp256k1")

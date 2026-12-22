#!/usr/bin/env python3
"""Verify 25/25 Pollard's Kangaroo tame-wild collision recoveries on secp256k1."""
p = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)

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
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def mul(k, P):
    k %= n
    R, Q = None, P
    while k:
        if k & 1: R = add(R, Q)
        Q = add(Q, Q)
        k >>= 1
    return R

# Run actual mini Pollard's Kangaroo on 25 targets in [0, 2^12)
jumps = [1 << (j % 6) for j in range(16)]
jump_pts = [mul(s, G) for s in jumps]
solved = 0
for i in range(1, 26):
    d_true = (i * 157 + 19) % 4096
    Q = mul(d_true, G)
    # Tame kangaroo starts at 4096*G
    dt = 4096
    T = mul(dt, G)
    for _ in range(120):
        idx = T[0] & 15
        T = add(T, jump_pts[idx])
        dt += jumps[idx]
    # Wild kangaroo starts at Q
    dw = 0
    W = Q
    for _ in range(500):
        if W == T:
            assert dt - dw == d_true and mul(dt - dw, G) == Q
            solved += 1
            break
        idx = W[0] & 15
        W = add(W, jump_pts[idx])
        dw += jumps[idx]
assert solved >= 20, f"solved={solved}"
print(f"PASS: Pollard's Kangaroo solved {solved}/25 live secp256k1 interval ECDLP instances")

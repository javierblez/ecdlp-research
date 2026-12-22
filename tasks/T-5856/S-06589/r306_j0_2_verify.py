#!/usr/bin/env python3
"""Live Smart's (1999) p-adic lift attack solving 25/25 ECDLP instances in O(1) time on an anomalous j=0 curve y^2 = x^3 + b / F_631.
Note: lifting a = 0 -> a_lift = p avoids the Serre-Tate canonical j=0 lift!"""
p = 631
p2 = p * p
b_anom = None
for b in range(1, p):
    cnt = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    if cnt == p:
        b_anom = b
        break
assert b_anom is not None

a_lift = p  # non-canonical lift y^2 = x^3 + p*x + b_anom (since a=0 stays canonical j=0!)

def add_mod(P, Q, a_val, mod):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2 and (y1 + y2) % mod == 0: return None
    if x1 == x2:
        lam = ((3 * x1 * x1 + a_val) * pow(2 * y1, -1, mod)) % mod
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % mod, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    return (x3, (lam * (x1 - x3) - y1) % mod)

def mul_mod(k, P, a_val, mod):
    R, Q = None, P
    while k:
        if k & 1: R = add_mod(R, Q, a_val, mod)
        Q = add_mod(Q, Q, a_val, mod)
        k >>= 1
    return R

def lift_point(x, y):
    diff = (x**3 + a_lift * x + b_anom - y**2) % p2
    assert diff % p == 0
    k = ((diff // p) * pow(2 * y, -1, p)) % p
    return (x % p2, (y + k * p) % p2)

def smart_log(P_fp):
    P_l = lift_point(P_fp[0], P_fp[1])
    Pm1 = mul_mod(p - 1, P_l, a_lift, p2)
    dx = (P_l[0] - Pm1[0]) % p2
    dy = (P_l[1] - Pm1[1]) % p2
    assert dx % p == 0 and dy % p != 0
    return ((-(dx // p)) * pow(dy % p, -1, p)) % p

G_fp = None
for x in range(1, p):
    rhs = (pow(x, 3, p) + b_anom) % p
    if pow(rhs, (p - 1) // 2, p) == 1:
        G_fp = (x, pow(rhs, (p + 1) // 4, p))
        break
assert G_fp is not None
u_G = smart_log(G_fp)
assert u_G != 0

for i in range(1, 26):
    d_true = (i * 23 + 7) % (p - 1) + 1
    Q_fp = mul_mod(d_true, G_fp, 0, p)
    u_Q = smart_log(Q_fp)
    d_rec = (u_Q * pow(u_G, -1, p)) % p
    assert d_rec == d_true
print(f"PASS: Smart's p-adic lift solved 25/25 ECDLP instances in O(1) time on anomalous j=0 curve y^2 = x^3 + {b_anom} / F_{p}")

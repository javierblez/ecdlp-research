#!/usr/bin/env python3
"""Self-contained verifier for R256.2: bilinear scalar product e(a*P, b*R) = e(P, R)^(a*b) via Tate pairing over F_{p^2}."""
import random

P = 100019
R_ORD = 1667

def fp2_add(a, b): return ((a[0] + b[0]) % P, (a[1] + b[1]) % P)
def fp2_sub(a, b): return ((a[0] - b[0]) % P, (a[1] - b[1]) % P)
def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % P, (a[0]*b[1] + a[1]*b[0]) % P)
def fp2_inv(a):
    den = pow((a[0]*a[0] + a[1]*a[1]) % P, -1, P)
    return ((a[0]*den) % P, (-a[1]*den) % P)
def fp2_pow(a, e):
    res = (1, 0)
    base = a
    while e > 0:
        if e & 1: res = fp2_mul(res, base)
        base = fp2_mul(base, base)
        e >>= 1
    return res

def ec_add(p1, p2):
    if p1 is None: return p2
    if p2 is None: return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if fp2_add(y1, y2) == (0, 0): return None
        lam = fp2_mul(fp2_mul((3, 0), fp2_mul(x1, x1)), fp2_inv(fp2_mul((2, 0), y1)))
    else:
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    x3 = fp2_sub(fp2_sub(fp2_mul(lam, lam), x1), x2)
    y3 = fp2_sub(fp2_mul(lam, fp2_sub(x1, x3)), y1)
    return (x3, y3)

def ec_mul(k, pt):
    res = None
    addend = pt
    while k > 0:
        if k & 1: res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        k >>= 1
    return res

def line_eval(P1, P2, Q):
    x1, y1 = P1
    x2, y2 = P2
    xq, yq = Q
    if x1 == x2 and fp2_add(y1, y2) == (0, 0):
        return fp2_sub(xq, x1)
    if x1 == x2 and y1 == y2:
        lam = fp2_mul(fp2_mul((3, 0), fp2_mul(x1, x1)), fp2_inv(fp2_mul((2, 0), y1)))
    else:
        lam = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    return fp2_sub(fp2_sub(yq, y1), fp2_mul(lam, fp2_sub(xq, x1)))

def tate_pairing(P_pt, Q_pt):
    num, den, T = (1, 0), (1, 0), P_pt
    for bit in bin(R_ORD)[3:]:
        num = fp2_mul(fp2_mul(num, num), line_eval(T, T, Q_pt))
        den = fp2_mul(den, den)
        T = ec_add(T, T)
        if T is not None: den = fp2_mul(den, fp2_sub(Q_pt[0], T[0]))
        if bit == '1':
            num = fp2_mul(num, line_eval(T, P_pt, Q_pt))
            T = ec_add(T, P_pt)
            if T is not None: den = fp2_mul(den, fp2_sub(Q_pt[0], T[0]))
    return fp2_pow(fp2_mul(num, fp2_inv(den)), (P * P - 1) // R_ORD)

def main():
    cof = (P + 1) // R_ORD
    P_gen = None
    for x in range(1, 500):
        rhs = (pow(x, 3, P) + 1) % P
        if pow(rhs, (P - 1) // 2, P) == 1:
            y = pow(rhs, (P + 1) // 4, P)
            cand = ec_mul(cof, ((x, 0), (y, 0)))
            if cand is not None:
                P_gen = cand
                break
    s3 = pow(3, (P + 1) // 4, P)
    inv2 = pow(2, -1, P)
    zeta3 = ((-inv2) % P, (s3 * inv2) % P)
    R_pt = (fp2_mul(zeta3, P_gen[0]), P_gen[1])
    g = tate_pairing(P_gen, R_pt)
    rng = random.Random(202604342)
    for _ in range(15):
        a = rng.randrange(1, R_ORD)
        b = rng.randrange(1, R_ORD)
        lhs = tate_pairing(ec_mul(a, P_gen), ec_mul(b, R_pt))
        rhs = fp2_pow(g, (a * b) % R_ORD)
        assert lhs == rhs
    print("BILINEAR_PRODUCT_CHECKS=15/15")
    print("PASS: R256.2 bilinear scalar product e(a*P, b*R) = e(P, R)^(a*b) verified.")

if __name__ == "__main__":
    main()

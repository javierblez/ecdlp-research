#!/usr/bin/env python3
"""Self-contained verifier for R256.1: real Miller's loop Tate pairing MOV attack over supersingular E/F_p -> F_{p^2}^*."""
import math, random

# Supersingular curve E: y^2 = x^3 + 1 over p = 100019 (p = 11 mod 12, #E(F_p) = p + 1 = 100020 = 60 * 1667)
P = 100019
R_ORD = 1667

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0: return False
    return True

# F_{p^2} = F_p[i] / (i^2 + 1) since p = 3 mod 4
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
    num = (1, 0)
    den = (1, 0)
    T = P_pt
    bits = bin(R_ORD)[3:]
    for bit in bits:
        num = fp2_mul(fp2_mul(num, num), line_eval(T, T, Q_pt))
        den = fp2_mul(den, den)
        T = ec_add(T, T)
        if T is not None:
            den = fp2_mul(den, fp2_sub(Q_pt[0], T[0]))
        if bit == '1':
            num = fp2_mul(num, line_eval(T, P_pt, Q_pt))
            T = ec_add(T, P_pt)
            if T is not None:
                den = fp2_mul(den, fp2_sub(Q_pt[0], T[0]))
    f = fp2_mul(num, fp2_inv(den))
    return fp2_pow(f, (P * P - 1) // R_ORD)

def bsgs_fp2(g, h, order):
    m = int(math.isqrt(order)) + 1
    table = {}
    cur = (1, 0)
    for j in range(m):
        table[cur] = j
        cur = fp2_mul(cur, g)
    factor = fp2_pow(fp2_inv(g), m)
    gamma = h
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % order
        gamma = fp2_mul(gamma, factor)
    raise RuntimeError("BSGS failed")

def main():
    assert is_prime(P) and is_prime(R_ORD) and P % 12 == 11 and (P + 1) % R_ORD == 0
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
    assert P_gen is not None and ec_mul(R_ORD, P_gen) is None
    s3 = pow(3, (P + 1) // 4, P)
    assert (s3 * s3) % P == 3
    inv2 = pow(2, -1, P)
    zeta3 = ((-inv2) % P, (s3 * inv2) % P)
    assert fp2_add(fp2_add(fp2_mul(zeta3, zeta3), zeta3), (1, 0)) == (0, 0)
    R_pt = (fp2_mul(zeta3, P_gen[0]), P_gen[1])

    g = tate_pairing(P_gen, R_pt)
    assert g != (1, 0) and fp2_pow(g, R_ORD) == (1, 0)

    rng = random.Random(20260434)
    solved = 0
    for _ in range(15):
        k_true = rng.randrange(1, R_ORD)
        Q_pt = ec_mul(k_true, P_gen)
        h = tate_pairing(Q_pt, R_pt)
        assert h == fp2_pow(g, k_true)
        k_rec = bsgs_fp2(g, h, R_ORD)
        assert k_rec == k_true
        solved += 1
    print(f"MOV_TATE_PAIRING_ECDLP_SOLVED={solved}/15 (p={P}, r={R_ORD})")
    print("PASS: R256.1 MOV bilinear pairing transfer and 15/15 Tate-pairing ECDLP solves verified.")

if __name__ == "__main__":
    main()

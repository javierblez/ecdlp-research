#!/usr/bin/env python3
import random

# Demonstrate Xedni reduction soundness on an explicit rank-1 elliptic curve E(Q) -> E(F_p)
# Curve E : y^2 = x^3 - 2 over Q has rational point Pt = (3, 5) of infinite order!
# Compute exact rational multiples k*Pt in E(Q) via exact Fraction arithmetic, reduce mod p,
# and verify any integer relation c1*Pt + c2*Qt = O in E(Q) reduces to c1*pi(Pt) + c2*pi(Qt) = O in E(F_p)!
from fractions import Fraction

def ec_add_Q(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0: return None
        lam = (3 * x1 * x1) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)

def ec_mul_Q(k, P):
    R = None; A = P
    while k > 0:
        if k & 1: R = ec_add_Q(R, A)
        A = ec_add_Q(A, A)
        k >>= 1
    return R

def red_mod_p(Pt, p):
    if Pt is None: return None
    x, y = Pt
    rx = (x.numerator * pow(x.denominator, -1, p)) % p
    ry = (y.numerator * pow(y.denominator, -1, p)) % p
    return (rx, ry)

def ec_add_fp(A, B, p):
    if A is None: return B
    if B is None: return A
    x1, y1 = A; x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3*x1*x1) * pow(2*y1, p-2, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, p-2, p) % p
    x3 = (lam*lam - x1 - x2) % p
    return (x3, (lam*(x1 - x3) - y1) % p)

def ec_mul_fp(k, A, p):
    R = None
    while k > 0:
        if k & 1: R = ec_add_fp(R, A, p)
        A = ec_add_fp(A, A, p)
        k >>= 1
    return R

def main():
    Pt = (Fraction(3), Fraction(5))  # 5^2 = 3^3 - 2 on E(Q)
    # Precompute 1*Pt .. 6*Pt in E(Q) (already huge height growth!)
    mults_Q = {k: ec_mul_Q(k, Pt) for k in range(1, 7)}
    # Check reduction mod 10 good primes p > 500
    primes = [509, 521, 523, 541, 547, 557, 563, 569, 571, 577]
    checked = 0
    for p in primes:
        P_fp = red_mod_p(Pt, p)
        for d in range(2, 7):
            Qt = mults_Q[d]
            if Qt[0].denominator % p == 0 or Qt[1].denominator % p == 0: continue
            Q_fp = red_mod_p(Qt, p)
            # In E(Q), d*Pt - Qt = O -> mod p, d*P_fp == Q_fp
            assert ec_mul_fp(d, P_fp, p) == Q_fp
            checked += 1
    assert checked >= 40
    # Also note canonical height growth: denominator bits of 6*Pt on E(Q) already blow up!
    max_den_bits = mults_Q[6][0].denominator.bit_length()
    print(f"PASS: R136.1 verified Xedni reduction homomorphism E(Q)->E(F_p) on {checked} exact rational lifts (6*Pt denom already {max_den_bits} bits)")

if __name__ == "__main__":
    main()

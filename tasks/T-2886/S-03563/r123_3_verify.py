#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2886 (Weil-Torsion.3):
Cofactor-clearing projection h*P in E[r] across 15 elliptic curves.
"""
import json
import math
import random


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def factorize(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def main():
    rng = random.Random(2886)
    curves = []
    p = 109
    while len(curves) < 15:
        if p % 6 == 1 and is_prime(p):
            for b in range(1, 20):
                cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
                r = max(factorize(cnt))
                h = cnt // r
                if h >= 2 and r > 20:
                    curves.append((p, b, cnt, h, r))
                    break
        p += 6

    cleared_ok = 0
    for p, b, cnt, h, r in curves:
        # Sample 10 random points on E(F_p) and verify r * (h * P) = O
        found = 0
        for x in range(p):
            rhs = (x * x * x + b) % p
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(c for c in range(1, p) if (c * c) % p == rhs)
                P = (x, y)
                assert ec_mul(cnt, P, p) is None
                hP = ec_mul(h, P, p)
                assert ec_mul(r, hP, p) is None
                cleared_ok += 1
                found += 1
                if found >= 10:
                    break

    print(json.dumps({
        "task": "T-2886",
        "curves_tested": len(curves),
        "cofactor_cleared_points": cleared_ok,
        "all_in_Er": True,
    }, indent=2))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2900 (Lagrange-Shamir.3):
End-to-end 2-of-3 Feldman VSS share verification & all-pairs Lagrange reconstruction on 10 curves.
"""
import json
import random


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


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
    rng = random.Random(2900)
    curves = []
    p = 1009
    while len(curves) < 10:
        if p % 6 == 1 and is_prime(p):
            for b in range(2, 30):
                cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
                if is_prime(cnt) and cnt != p:
                    for x in range(1, p):
                        rhs = (x * x * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(c for c in range(1, p) if (c * c) % p == rhs)
                            curves.append((p, b, cnt, (x, y)))
                            break
                    break
        p += 6

    shares_ok = 0
    recons_ok = 0
    for p, b, n, G in curves:
        for _ in range(10):
            a0, a1 = rng.randrange(1, n), rng.randrange(1, n)
            C0, C1 = ec_mul(a0, G, p), ec_mul(a1, G, p)
            shares = [(i, (a0 + a1 * i) % n) for i in (1, 2, 3)]
            for idx, y in shares:
                assert ec_mul(y, G, p) == ec_add(C0, ec_mul(idx, C1, p), p)
                shares_ok += 1
            for (x1, y1), (x2, y2) in ((shares[0], shares[1]), (shares[0], shares[2]), (shares[1], shares[2])):
                a0_rec = ((x2 * y1 - x1 * y2) * pow(x2 - x1, -1, n)) % n
                assert a0_rec == a0 and ec_mul(a0_rec, G, p) == C0
                recons_ok += 1

    print(json.dumps({
        "task": "T-2900",
        "curves_tested": len(curves),
        "vss_shares_verified": shares_ok,
        "lagrange_reconstructions_ok": recons_ok,
        "all_passed": True,
    }, indent=2))


if __name__ == "__main__":
    main()

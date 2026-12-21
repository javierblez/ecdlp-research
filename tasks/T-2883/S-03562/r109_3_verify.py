#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2883 (ElGamal-EC.3):
End-to-end 2-of-2 threshold EC-ElGamal encryption, rerandomization & decryption on 10 j=0 curves.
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


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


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
    rng = random.Random(2883)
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

    thresh_ok = 0
    for p, b, n, G in curves:
        for _ in range(10):
            d1, d2 = rng.randrange(2, n - 1), rng.randrange(2, n - 1)
            Q = ec_add(ec_mul(d1, G, p), ec_mul(d2, G, p), p)
            M = ec_mul(rng.randrange(1, n), G, p)
            k, rr = rng.randrange(1, n), rng.randrange(1, n)
            C1 = ec_add(ec_mul(k, G, p), ec_mul(rr, G, p), p)
            C2 = ec_add(ec_add(M, ec_mul(k, Q, p), p), ec_mul(rr, Q, p), p)
            D1, D2 = ec_mul(d1, C1, p), ec_mul(d2, C1, p)
            M_rec = ec_add(C2, ec_neg(ec_add(D1, D2, p), p), p)
            assert M_rec == M
            thresh_ok += 1

    print(json.dumps({
        "task": "T-2883",
        "curves_tested": len(curves),
        "threshold_decryptions_ok": thresh_ok,
        "all_passed": True,
    }, indent=2))


if __name__ == "__main__":
    main()

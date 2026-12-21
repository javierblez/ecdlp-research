#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R127.1 (FROST 2-of-n partial-signature aggregation)."""
import json
import math
import random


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
    rng = random.Random(1271)
    p = 1009
    for b in range(2, 30):
        cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
        if all(cnt % d != 0 for d in range(2, math.isqrt(cnt) + 1)):
            r = cnt
            G = next((x, next(c for c in range(1, p) if (c * c) % p == (x * x * x + b) % p)) for x in range(1, p) if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1)
            break

    for _ in range(100):
        a0, a1 = rng.randrange(2, r - 1), rng.randrange(1, r)
        s1, s2 = (a0 + a1 * 1) % r, (a0 + a1 * 2) % r
        L1, L2 = (2 * pow(2 - 1, -1, r)) % r, (1 * pow(1 - 2, -1, r)) % r
        Y = ec_mul(a0, G, p)
        Y1, Y2 = ec_mul(s1, G, p), ec_mul(s2, G, p)
        assert ec_add(ec_mul(L1, Y1, p), ec_mul(L2, Y2, p), p) == Y
        k1, k2, e = rng.randrange(1, r), rng.randrange(1, r), rng.randrange(1, r)
        R1, R2 = ec_mul(k1, G, p), ec_mul(k2, G, p)
        z1 = (k1 + e * L1 * s1) % r
        z2 = (k2 + e * L2 * s2) % r
        assert ec_mul((z1 + z2) % r, G, p) == ec_add(ec_add(R1, R2, p), ec_mul(e, Y, p), p)
    print(json.dumps({"step": "R127.1", "p": p, "r": r, "trials": 100, "all_frost_agg_ok": True}, indent=2))


if __name__ == "__main__":
    main()

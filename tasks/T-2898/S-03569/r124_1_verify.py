#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R124.1 (Feldman VSS degree-1 & degree-2 verification)."""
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
    rng = random.Random(1241)
    p = 1009
    for b in range(2, 30):
        cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
        if all(cnt % d != 0 for d in range(2, math.isqrt(cnt) + 1)):
            r = cnt
            G = next((x, next(c for c in range(1, p) if (c * c) % p == (x * x * x + b) % p)) for x in range(1, p) if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1)
            break

    for _ in range(100):
        a0, a1, a2 = rng.randrange(1, r), rng.randrange(1, r), rng.randrange(1, r)
        C0, C1, C2 = ec_mul(a0, G, p), ec_mul(a1, G, p), ec_mul(a2, G, p)
        x = rng.randrange(1, r)
        s1 = (a0 + a1 * x) % r
        assert ec_mul(s1, G, p) == ec_add(C0, ec_mul(x, C1, p), p)
        s2 = (a0 + a1 * x + a2 * x * x) % r
        assert ec_mul(s2, G, p) == ec_add(ec_add(C0, ec_mul(x, C1, p), p), ec_mul((x * x) % r, C2, p), p)
    print(json.dumps({"step": "R124.1", "p": p, "r": r, "trials": 100, "all_vss_ok": True}, indent=2))


if __name__ == "__main__":
    main()

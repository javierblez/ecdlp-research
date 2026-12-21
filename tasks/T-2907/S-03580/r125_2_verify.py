#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R125.2 (Horner radix-W window evaluation)."""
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
    rng = random.Random(1252)
    p = 1009
    for b in range(2, 30):
        cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
        if all(cnt % d != 0 for d in range(2, math.isqrt(cnt) + 1)):
            r = cnt
            G = next((x, next(c for c in range(1, p) if (c * c) % p == (x * x * x + b) % p)) for x in range(1, p) if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1)
            break

    W = 16
    for _ in range(100):
        s = rng.randrange(1, r)
        c0 = s % W
        c1 = (s // W) % W
        c2 = s // (W * W)
        lhs = ec_mul(s, G, p)
        rhs = ec_add(ec_add(ec_mul(c2 * W * W, G, p), ec_mul(c1 * W, G, p), p), ec_mul(c0, G, p), p)
        assert lhs == rhs
    print(json.dumps({"step": "R125.2", "p": p, "r": r, "W": W, "trials": 100, "all_radix_window_ok": True}, indent=2))


if __name__ == "__main__":
    main()

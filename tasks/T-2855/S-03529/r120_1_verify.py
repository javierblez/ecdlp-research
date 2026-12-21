#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0001:R120.1 (BSGS collision soundness & coverage)."""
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
    rng = random.Random(1201)
    # Prime-order j=0 curve y^2 = x^3 + 7 mod 1009? Check small certified prime-order curve:
    # p = 1009, b = 11 -> find prime-order b
    p = 1009
    for b in range(2, 30):
        cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
        if all(cnt % d != 0 for d in range(2, math.isqrt(cnt) + 1)):
            r = cnt
            G = next((x, next(c for c in range(1, p) if (c * c) % p == (x * x * x + b) % p)) for x in range(1, p) if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1)
            break

    m = math.isqrt(r) + 1
    table = {}
    cur = None
    for j in range(m):
        table[cur] = j
        cur = ec_add(cur, G, p)
    mG_neg = ec_neg(ec_mul(m, G, p), p)
    solved = 0
    for _ in range(100):
        x = rng.randrange(0, r)
        Q = ec_mul(x, G, p)
        gamma = Q
        for i in range(m + 1):
            if gamma in table:
                x_rec = i * m + table[gamma]
                assert x_rec == x and ec_mul(x_rec, G, p) == Q
                solved += 1
                break
            gamma = ec_add(gamma, mG_neg, p)
    assert solved == 100
    print(json.dumps({"step": "R120.1", "p": p, "r": r, "m": m, "solved": solved, "all_exact": True}, indent=2))


if __name__ == "__main__":
    main()

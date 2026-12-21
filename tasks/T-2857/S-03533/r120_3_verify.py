#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2857 (BSGS-Tradeoff.3):
Empirical BSGS space-time Pareto frontier across 10 certified prime-order curves.
"""
import json
import math
import random


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        if n == p:
            return True
        if n % p == 0:
            return False
    return all(n % d != 0 for d in range(37, math.isqrt(n) + 1, 2))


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


def bsgs_solve(G, Q, r, S, p):
    table = {}
    cur = None
    for j in range(S):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, G, p)
    sG_neg = ec_neg(ec_mul(S, G, p), p)
    gamma = Q
    T = (r + S - 1) // S
    for i in range(T + 1):
        if gamma in table:
            return i * S + table[gamma], i
        gamma = ec_add(gamma, sG_neg, p)
    raise ValueError("BSGS failed")


def main():
    rng = random.Random(2857)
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

    stats = {m: [] for m in ("0.5x", "1.0x", "2.0x")}
    total_solves = 0
    for p, b, r, G in curves:
        s0 = math.isqrt(r) + 1
        configs = [("0.5x", max(2, s0 // 2)), ("1.0x", s0), ("2.0x", 2 * s0)]
        for _ in range(10):
            x = rng.randrange(1, r)
            Q = ec_mul(x, G, p)
            for label, S in configs:
                x_rec, gsteps = bsgs_solve(G, Q, r, S, p)
                assert x_rec == x
                stats[label].append(gsteps / math.sqrt(r))
                total_solves += 1

    print(json.dumps({
        "task": "T-2857",
        "curves_tested": len(curves),
        "total_solves": total_solves,
        "mean_giant_steps_over_sqrt_r": {k: round(sum(v) / len(v), 3) for k, v in stats.items()},
        "all_exact": True,
    }, indent=2))


if __name__ == "__main__":
    main()

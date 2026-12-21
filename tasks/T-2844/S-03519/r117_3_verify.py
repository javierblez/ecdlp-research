#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2844 (Kangaroo.3):
Blind real-EC Pollard-Kangaroo interval calibration across 10 prime-order curves.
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


def ec_add(P, Q, p, a=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a=0):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def kangaroo_solve(P, Q, a_lo, W, p, r):
    """Tame-wild Pollard-Kangaroo with DP trap on [a_lo, a_lo + W]."""
    b = a_lo + W
    m = max(2, math.isqrt(W) // 2)
    # 16 jump sizes with mean ~ m
    jumps = [max(1, (m * (i + 1)) // 8) for i in range(16)]
    jump_pts = [ec_mul(j, P, p) for j in jumps]
    tame_steps = max(20, int(2.5 * math.isqrt(W)))
    tame_pos = ec_mul(b, P, p)
    tame_dist = 0
    traps = {tame_pos: b}
    for _ in range(tame_steps):
        idx = (tame_pos[0] if tame_pos else 0) & 15
        tame_pos = ec_add(tame_pos, jump_pts[idx], p)
        tame_dist += jumps[idx]
        traps[tame_pos] = b + tame_dist

    # Wild kangaroo with standard restart on rare overshoot
    steps = tame_steps
    for restart in range(16):
        offset = restart * 3
        wild_pos = ec_add(Q, ec_mul(offset, P, p), p) if offset else Q
        wild_dist = offset
        max_wild = 4 * tame_steps
        for _ in range(max_wild):
            if wild_pos in traps:
                x = (traps[wild_pos] - wild_dist) % r
                return x, steps
            idx = (wild_pos[0] if wild_pos else 0) & 15
            wild_pos = ec_add(wild_pos, jump_pts[idx], p)
            wild_dist += jumps[idx]
            steps += 1
    return None, steps


def main():
    rng = random.Random(2844)
    # 10 certified prime-order j=0 curves around 11-12 bits
    curves = []
    p = 2017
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

    W = 512
    solved = 0
    ratios = []
    for p, b, r, G in curves:
        for _ in range(10):
            a_lo = rng.randrange(1, r - W - 1)
            secret = rng.randrange(a_lo, a_lo + W)
            Q = ec_mul(secret, G, p)
            x_rec, steps = kangaroo_solve(G, Q, a_lo, W, p, r)
            assert x_rec == secret and ec_mul(x_rec, G, p) == Q
            ratios.append(steps / math.sqrt(W))
            solved += 1

    print(json.dumps({
        "task": "T-2844",
        "curves_tested": len(curves),
        "total_solves": solved,
        "interval_width_W": W,
        "mean_steps_over_sqrtW": round(sum(ratios) / len(ratios), 3),
        "all_exact": True,
    }, indent=2))


if __name__ == "__main__":
    main()

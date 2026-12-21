#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-2849 (Pohlig-Hellman.3):
Empirical smooth-order Pohlig-Hellman vs prime-order BSGS ECDLP benchmark across 12 curves.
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


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a=0):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def bsgs_ops(P, Q, order, p, a=0):
    m = math.isqrt(order) + 1
    table = {}
    cur = None
    ops = 0
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, P, p, a)
        ops += 1
    mP_neg = ec_neg(ec_mul(m, P, p, a), p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            return (i * m + table[gamma]) % order, ops
        gamma = ec_add(gamma, mP_neg, p, a)
        ops += 1
    raise ValueError("BSGS failed")


def pohlig_hellman_ops(P, Q, order, p, a=0):
    fac = factorize(order)
    rems = []
    mods = []
    total_ops = 0
    for q, e in fac.items():
        pe = q ** e
        # Solve x mod q^e by lifting digit-by-digit
        x_pe = 0
        P_sub = ec_mul(order // q, P, p, a)
        for k in range(e):
            # Target: ((order // q^{k+1}) * (Q - x_pe * P))
            rhs = ec_add(Q, ec_neg(ec_mul(x_pe, P, p, a), p), p, a)
            hk = ec_mul(order // (q ** (k + 1)), rhs, p, a)
            dk, ops = bsgs_ops(P_sub, hk, q, p, a)
            total_ops += ops
            x_pe += dk * (q ** k)
        rems.append(x_pe)
        mods.append(pe)
    # CRT recombination
    M = order
    x = 0
    for r_i, m_i in zip(rems, mods):
        Mi = M // m_i
        yi = pow(Mi, -1, m_i)
        x = (x + r_i * Mi * yi) % M
    return x, total_ops


def point_order(P, group_order, p, a=0):
    ord_p = group_order
    for q in factorize(group_order):
        while ord_p % q == 0 and ec_mul(ord_p // q, P, p, a) is None:
            ord_p //= q
    return ord_p


def find_curves():
    smooth_curves = []
    prime_curves = []
    p = 2003
    while len(smooth_curves) < 6 or len(prime_curves) < 6:
        if is_prime(p):
            for b in range(1, 25):
                cnt = 1 + sum(1 if (x * x * x + b) % p == 0 else (2 if pow((x * x * x + b) % p, (p - 1) // 2, p) == 1 else 0) for x in range(p))
                fac = factorize(cnt)
                max_f = max(fac)
                if len(prime_curves) < 6 and is_prime(cnt) and cnt != p:
                    for x in range(1, p):
                        rhs = (x * x * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(c for c in range(1, p) if (c * c) % p == rhs)
                            prime_curves.append((p, b, cnt, (x, y)))
                            break
                    break
                if len(smooth_curves) < 6 and max_f <= 29 and cnt > 1500:
                    # find a point of large smooth order (> 1000)
                    for x in range(1, p):
                        rhs = (x * x * x + b) % p
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            y = pow(rhs, (p + 1) // 4, p) if p % 4 == 3 else next(c for c in range(1, p) if (c * c) % p == rhs)
                            ord_g = point_order((x, y), cnt, p)
                            if ord_g > 1000 and max(factorize(ord_g)) <= 29:
                                smooth_curves.append((p, b, ord_g, (x, y)))
                                break
                    if smooth_curves and smooth_curves[-1][0] == p:
                        break
        p += 2
    return smooth_curves, prime_curves


def main():
    rng = random.Random(2849)
    smooth_curves, prime_curves = find_curves()
    smooth_ops = []
    prime_ops = []
    for p, b, ord_g, G in smooth_curves:
        for _ in range(5):
            k = rng.randrange(1, ord_g)
            Q = ec_mul(k, G, p)
            x, ops = pohlig_hellman_ops(G, Q, ord_g, p)
            assert x == k and ec_mul(x, G, p) == Q
            smooth_ops.append(ops)
    for p, b, ord_g, G in prime_curves:
        for _ in range(5):
            k = rng.randrange(1, ord_g)
            Q = ec_mul(k, G, p)
            x, ops = bsgs_ops(G, Q, ord_g, p)
            assert x == k and ec_mul(x, G, p) == Q
            prime_ops.append(ops)

    print(json.dumps({
        "task": "T-2849",
        "smooth_curves": len(smooth_curves),
        "prime_curves": len(prime_curves),
        "smooth_solves": len(smooth_ops),
        "prime_solves": len(prime_ops),
        "mean_smooth_ph_ops": round(sum(smooth_ops) / len(smooth_ops), 2),
        "mean_prime_bsgs_ops": round(sum(prime_ops) / len(prime_ops), 2),
        "all_exact": True,
    }, indent=2))


if __name__ == "__main__":
    main()

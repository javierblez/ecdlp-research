#!/usr/bin/env python3
"""
R74.3 pure-Python stdlib verifier: Blind real-EC rectangular BSGS calibration
on two certified prime-order curves (20-bit & 24-bit r) across 4 aspect ratios
alpha in {0.5, 1.0, 2.0, 4.0}. Solves and independently certifies [n]P == Q
for 24 blind runs (3 targets x 4 aspect ratios x 2 curves) in < 1s.
"""
import json
import math
import random
import statistics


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
    for a in (2, 3, 5, 7, 11):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_order_bsgs(a, b, p, rng):
    lo = max(1, p + 1 - int(2 * math.isqrt(p)) - 2)
    hi = p + 1 + int(2 * math.isqrt(p)) + 2
    width = hi - lo + 1
    m = math.isqrt(width) + 1
    cands = None
    for _ in range(8):
        while True:
            x = rng.randrange(p)
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        table = {}
        cur = None
        for j in range(m):
            if cur not in table:
                table[cur] = j
            cur = ec_add(cur, P, a, p)
        step = ec_mul(m, P, a, p)
        cur = ec_mul(lo, P, a, p)
        hits = set()
        for i in range((width // m) + 2):
            if cur in table:
                val = lo + i * m - table[cur]
                if lo <= val <= hi and ec_mul(val, P, a, p) is None:
                    hits.add(val)
            cur = ec_add(cur, step, a, p)
        cands = hits if cands is None else (cands & hits)
        if len(cands) == 1:
            return next(iter(cands)), P
    raise RuntimeError("BSGS failed")


def find_prime_order_curve(bits, seed):
    rng = random.Random(seed)
    p = (1 << (bits - 1)) + 3
    while True:
        if is_prime(p):
            for b in range(1, 30):
                a = 2
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                r, P = ec_order_bsgs(a, b, p, rng)
                if is_prime(r) and ec_mul(r, P, a, p) is None:
                    return {"p": p, "a": a, "b": b, "r": r, "P": P}
        p += 2


def solve_rect_bsgs(P, Q, r, M, a, p):
    L = (r + M - 1) // M
    table = {}
    cur = None
    ops = 0
    for j in range(M):
        table[cur] = j
        cur = ec_add(cur, P, a, p)
        ops += 1
    step = ec_neg(ec_mul(M, P, a, p), p)
    cur = Q
    for i in range(L + 1):
        if cur in table:
            return (i * M + table[cur]) % r, ops
        cur = ec_add(cur, step, a, p)
        ops += 1
    raise RuntimeError("Rect BSGS failed")


def main():
    c20 = find_prime_order_curve(20, seed=7420)
    c24 = find_prime_order_curve(24, seed=7424)
    curves = [("ec-20b", c20), ("ec-24b", c24)]
    alphas = [0.5, 1.0, 2.0, 4.0]
    n_targets = 3  # 3 targets x 4 alphas x 2 curves = 24 blind solves

    cells = []
    total_certs = 0
    for cname, cv in curves:
        p, a, r, P = cv["p"], cv["a"], cv["r"], cv["P"]
        sqr = math.sqrt(r)
        for alpha in alphas:
            M = max(1, int(round(alpha * sqr)))
            ops_list = []
            for idx in range(n_targets):
                rng = random.Random(74300 + idx + int(alpha * 100) + (0 if cname == "ec-20b" else 500))
                secret = rng.randrange(2, r - 1)
                Q = ec_mul(secret, P, a, p)
                n_rec, ops = solve_rect_bsgs(P, Q, r, M, a, p)
                assert n_rec == secret and ec_mul(n_rec, P, a, p) == Q
                ops_list.append(ops)
                total_certs += 1
            cells.append({
                "curve": cname,
                "r_bits": r.bit_length(),
                "alpha": alpha,
                "M": M,
                "mean_ops_over_sqrtr": round(statistics.mean(ops_list) / sqr, 4),
                "theory_exp_over_sqrtr": round(alpha + 0.5 / alpha, 4),
            })

    out = {
        "ok": True,
        "curves_certified": len(curves),
        "total_certificates_verified": total_certs,
        "cells": cells,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

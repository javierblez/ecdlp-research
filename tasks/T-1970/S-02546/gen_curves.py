#!/usr/bin/env python3
"""Generate and self-certify 10 fresh 40-bit j=0 prime-order curves for T-1970."""
import json
import math
import random
import sys
import time

TWO40 = 1 << 40


def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # deterministic for < 2^64
    for a in [2, 325, 9375, 28178, 450775, 9780504, 1795265022]:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    if p == 2:
        return n
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return r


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
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a=0):
    if k == 0 or P is None:
        return None
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def rep_a2_3b2(p):
    # p = a^2 + 3 b^2, return (a, b) with positive b
    lim = math.isqrt(p // 3)
    for b in range(1, lim + 1):
        rem = p - 3 * b * b
        a = math.isqrt(rem)
        if a * a == rem:
            return a, b
    return None


def find_point(p, b, rng):
    for _ in range(200):
        x = rng.randrange(p)
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        y = tonelli(rhs, p)
        if y is None:
            continue
        y = min(y, p - y)
        return (x, y)
    return None


def main():
    rng = random.Random(20261219_1970)
    used_p = set()
    curves = []
    attempts = 0
    t0 = time.time()
    while len(curves) < 10:
        attempts += 1
        # draw a 40-bit prime p == 1 mod 3, with p > 2^39 * 1.25
        raw = rng.randrange(1 << 39, 1 << 40)
        p = raw - (raw % 3) + 1
        if p >= (1 << 40):
            p -= 3
        if p < (3 << 38) or not is_prime(p):
            continue
        if p in used_p:
            continue
        used_p.add(p)
        rep = rep_a2_3b2(p)
        if rep is None:
            continue
        a, bb = rep
        traces = [2 * a, -a - 3 * bb, -a + 3 * bb]
        cand = []
        for t in traces:
            for tr in (t, -t):
                r = p + 1 - tr
                if r > (p + 1 + 2 * math.isqrt(p)) // 2 and r.bit_length() == 40 and is_prime(r):
                    cand.append((r, tr))
        if not cand:
            continue
        r, trace = cand[0]
        # find small curve b with point of order r
        curve_b = None
        P = None
        for btry in range(1, 300):
            Pt = find_point(p, btry, rng)
            if Pt is None:
                continue
            if ec_mul(r, Pt, p, 0) is None:
                curve_b = btry
                P = Pt
                break
        if curve_b is None:
            continue
        # beta of order 3
        beta = None
        for g in range(2, 200):
            bt = pow(g, (p - 1) // 3, p)
            if bt != 1 and pow(bt, 3, p) == 1:
                beta = bt
                break
        if beta is None:
            raise RuntimeError("no beta")
        assert (beta * beta + beta + 1) % p == 0
        # lambda with (beta*px, py) = [lambda]P
        s = tonelli((-3) % r, r)
        assert s is not None and s * s % r == (-3) % r
        inv2 = pow(2, -1, r)
        roots = [(((-1 + s) * inv2) % r), (((-1 - s) * inv2) % r)]
        phiP = (beta * P[0] % p, P[1])
        lam = None
        for root in roots:
            if ec_mul(root, P, p, 0) == phiP:
                lam = root
                break
        if lam is None:
            # should not happen, try inverse beta orientation by reporting failure
            raise RuntimeError("lambda not found for p=%d" % p)
        assert (lam * lam + lam + 1) % r == 0
        assert ec_mul(lam * lam, P, p, 0) == (beta * beta % p * P[0] % p, P[1])
        assert (P[1] * P[1] - (P[0] ** 3 + curve_b)) % p == 0
        assert ec_mul(r, P, p, 0) is None
        curves.append({
            "index": len(curves),
            "bits": p.bit_length(),
            "p": p,
            "a": 0,
            "b": curve_b,
            "r": r,
            "trace": trace,
            "beta": beta,
            "lambda": lam,
            "P": [P[0], P[1]],
        })
        print("curve %d: p=%d (%d bits) r=%d b=%d trace=%d beta=%d lambda=%d P=(%d,%d)" % (
            len(curves) - 1, p, p.bit_length(), r, curve_b, trace, beta, lam, P[0], P[1]), flush=True)
    out = {"seed": 20261219_1970, "curves": curves, "attempts": attempts, "gen_seconds": round(time.time() - t0, 2)}
    path = sys.argv[1] if len(sys.argv) > 1 else "curves40.json"
    with open(path, "w", encoding="utf-8") as f:
        json.dump(out, f, indent=2)
    print("wrote", path, "in", out["gen_seconds"], "s")


if __name__ == "__main__":
    main()

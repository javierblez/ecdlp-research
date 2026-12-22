#!/usr/bin/env python3
"""Auxiliary-curve B-smoothness density for Maurer CDH-to-ECDLP vs Dickman rho(u).

Pure-Python stdlib verifier. Samples 200 random non-singular short Weierstrass curves
E_aux/F_r for each of 40 primes (20 at 24-bit, 20 at 28-bit; 8,000 curves total),
computes exact #E_aux(F_r) via Hasse-interval BSGS, and compares empirical B-smooth
order frequencies at u in {2.0, 2.5, 3.0} against Dickman rho(u).

No sub-sqrt(r) ECDLP claim is made.
"""
import json
import math
import random
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13):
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


def ec_add(p1, p2, a: int, p: int):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * x1 * x1 + a) % p
        den = (2 * y1) % p
    else:
        num = (y2 - y1) % p
        den = (x2 - x1) % p
    lam = (num * pow(den, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, pt, a: int, p: int):
    if k < 0:
        k = -k
        if pt is not None:
            pt = (pt[0], (-pt[1]) % p)
    res = None
    cur = pt
    while k:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def random_point(a: int, b: int, p: int, rng: random.Random):
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            return (x, 0)
        if pow(rhs, (p - 1) // 2, p) == 1:
            # p % 4 == 3 or generic Tonelli-Shanks
            if p % 4 == 3:
                y = pow(rhs, (p + 1) // 4, p)
            else:
                # Tonelli-Shanks
                q = p - 1
                s = 0
                while q % 2 == 0:
                    q //= 2
                    s += 1
                z = 2
                while pow(z, (p - 1) // 2, p) != p - 1:
                    z += 1
                c = pow(z, q, p)
                r = pow(rhs, (q + 1) // 2, p)
                t = pow(rhs, q, p)
                m = s
                while t != 1:
                    i = 1
                    t2 = (t * t) % p
                    while t2 != 1:
                        t2 = (t2 * t2) % p
                        i += 1
                    b_ts = pow(c, 1 << (m - i - 1), p)
                    r = (r * b_ts) % p
                    c = (b_ts * b_ts) % p
                    t = (t * c) % p
                    m = i
                y = r
            return (x, y)


def bsgs_order(a: int, b: int, p: int, rng: random.Random) -> int:
    """Compute exact #E(F_p) using BSGS on the Hasse interval [lo, hi]."""
    lo = p + 1 - int(2 * math.isqrt(p)) - 2
    hi = p + 1 + int(2 * math.isqrt(p)) + 2
    width = hi - lo + 1
    m = math.isqrt(width) + 1

    # Find a point and determine order candidates in [lo, hi] via BSGS
    for _ in range(12):
        pt = random_point(a, b, p, rng)
        base = ec_mul(p + 1, pt, a, p)
        # Baby steps: j*pt for j in [-m..m] stored by x-coord? Use full point for exactness.
        baby = {None: 0}
        cur = None
        for j in range(1, m + 1):
            cur = ec_add(cur, pt, a, p)
            if cur not in baby:
                baby[cur] = j
        # Giant steps: step = m*pt
        step = ec_mul(m, pt, a, p)
        neg_step = None if step is None else (step[0], (-step[1]) % p)
        # Search k in [-kmax..kmax] such that base + k*step == ±j*pt
        kmax = (2 * math.isqrt(p) + 2) // m + 1
        hits = set()
        g_pos = base
        g_neg = base
        for k in range(0, kmax + 1):
            for sgn, g in ((1, g_pos), (-1, g_neg)):
                if k == 0 and sgn == -1:
                    continue
                if g in baby:
                    j = baby[g]
                    cand = p + 1 + sgn * k * m - j
                    if lo <= cand <= hi and ec_mul(cand, pt, a, p) is None:
                        hits.add(cand)
                if g is not None:
                    ng = (g[0], (-g[1]) % p)
                    if ng in baby:
                        j = baby[ng]
                        cand = p + 1 + sgn * k * m + j
                        if lo <= cand <= hi and ec_mul(cand, pt, a, p) is None:
                            hits.add(cand)
            g_pos = ec_add(g_pos, step, a, p)
            g_neg = ec_add(g_neg, neg_step, a, p)
        # Refine with candidate check on order
        if len(hits) == 1:
            return next(iter(hits))
        if len(hits) > 1:
            # Verify against a second independent point
            pt2 = random_point(a, b, p, rng)
            hits2 = [c for c in hits if ec_mul(c, pt2, a, p) is None]
            if len(hits2) == 1:
                return hits2[0]
            # Multiple orders divide all points? Use gcd of orders of pt, pt2 (fallback to smallest)
            if hits2:
                # Pick a few more points to disambiguate
                for _ in range(5):
                    pt3 = random_point(a, b, p, rng)
                    hits2 = [c for c in hits2 if ec_mul(c, pt3, a, p) is None]
                    if len(hits2) == 1:
                        return hits2[0]
                return hits2[0]
    raise RuntimeError(f"Failed to determine order for p={p}, a={a}, b={b}")


def largest_prime_factor(n: int) -> int:
    lpf = 1
    while n % 2 == 0:
        lpf = 2
        n //= 2
    d = 3
    while d * d <= n:
        while n % d == 0:
            lpf = d
            n //= d
        d += 2
    if n > 1:
        lpf = n
    return lpf


def wilson_ci_95(k: int, n: int) -> tuple[float, float]:
    z = 1.959963984540054
    p = k / n
    denom = 1.0 + z * z / n
    center = (p + z * z / (2.0 * n)) / denom
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / denom
    return (max(0.0, center - half), min(1.0, center + half))


def gen_primes(start: int, count: int) -> list[int]:
    out = []
    x = start if start % 2 == 1 else start + 1
    while len(out) < count:
        if is_prime(x):
            out.append(x)
        x += 2
    return out


def main() -> None:
    t0 = time.monotonic()
    rng = random.Random(20261222)

    primes_24 = gen_primes((1 << 23) + 1001, 20)
    primes_28 = gen_primes((1 << 27) + 1001, 20)
    primes = primes_24 + primes_28
    curves_per_prime = 200
    total_curves = len(primes) * curves_per_prime

    u_vals = [2.0, 2.5, 3.0]
    dickman = {2.0: 0.30685, 2.5: 0.13032, 3.0: 0.04861}
    smooth_counts = {u: 0 for u in u_vals}

    for r in primes:
        bs = {u: int(r ** (1.0 / u)) for u in u_vals}
        for _ in range(curves_per_prime):
            while True:
                a = rng.randrange(r)
                b = rng.randrange(r)
                if (4 * a * a * a + 27 * b * b) % r != 0:
                    break
            ord_e = bsgs_order(a, b, r, rng)
            lpf = largest_prime_factor(ord_e)
            for u in u_vals:
                if lpf <= bs[u]:
                    smooth_counts[u] += 1

    per_u = {}
    supported_u = 0
    refuted_flag = False
    for u in u_vals:
        k = smooth_counts[u]
        emp = k / total_curves
        rho = dickman[u]
        ratio = emp / rho
        ci_lo, ci_hi = wilson_ci_95(k, total_curves)
        in_band = 0.75 <= ratio <= 1.25
        ci_covers = ci_lo <= rho <= ci_hi
        if in_band and ci_covers:
            supported_u += 1
        if (ratio < 0.60 or ratio > 1.40) and not ci_covers:
            refuted_flag = True
        per_u[str(u)] = {
            "count": k,
            "empirical": round(emp, 5),
            "dickman_rho": rho,
            "ratio": round(ratio, 4),
            "wilson_95_ci": [round(ci_lo, 5), round(ci_hi, 5)],
            "in_075_125_band": in_band,
            "ci_covers_rho": ci_covers,
        }

    if supported_u >= 2:
        outcome = "supports"
    elif refuted_flag:
        outcome = "refutes"
    else:
        outcome = "inconclusive"

    result = {
        "ok": True,
        "no_sub_sqrt_claim": True,
        "outcome": outcome,
        "n_primes": len(primes),
        "curves_per_prime": curves_per_prime,
        "total_curves": total_curves,
        "per_u": per_u,
        "supported_u_count": supported_u,
        "elapsed_s": round(time.monotonic() - t0, 2),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result))


if __name__ == "__main__":
    main()

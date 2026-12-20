#!/usr/bin/env python3
"""
T-2514 (R54.2): Exact r - 1 = 6*m divisor-smoothness & G6-Cheon optimal-d cost census
across 12 certified prime-order j=0 pseudo-Mersenne curves (20-32 bits).
Pure Python stdlib.
"""
import json
import math


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def tonelli(n, p):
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


def factorize(n):
    facs = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs


def all_divisors(facs):
    divs = [1]
    for p, e in facs.items():
        nxt = []
        pe = 1
        for _ in range(e + 1):
            for v in divs:
                nxt.append(v * pe)
            pe *= p
        divs = nxt
    return sorted(divs)


def find_j0_orders(bits, count=3):
    found = []
    for c in range(1, 5000):
        p = (1 << bits) - c
        if p % 3 != 1 or not is_prime(p):
            continue
        s3 = tonelli(p - 3, p)
        if s3 is None:
            continue
        if s3 % 2 == 0:
            s3 = p - s3
        r0, r1 = 2 * p, s3
        lim = math.isqrt(4 * p)
        while r1 > lim:
            r0, r1 = r1, r0 % r1
        rem = 4 * p - r1 * r1
        if rem % 3 != 0:
            continue
        y = math.isqrt(rem // 3)
        if 3 * y * y != rem:
            continue
        t = r1
        orders = [
            p + 1 - t, p + 1 + t,
            p + 1 - (t + 3 * y) // 2, p + 1 + (t + 3 * y) // 2,
            p + 1 - (t - 3 * y) // 2, p + 1 + (t - 3 * y) // 2,
        ]
        for r_ord in orders:
            if r_ord % 6 == 1 and is_prime(r_ord):
                found.append((bits, p, c, r_ord))
                break
        if len(found) >= count:
            break
    return found


def main():
    curves = []
    for bits in (20, 24, 28, 32):
        curves.extend(find_j0_orders(bits, count=3))
    assert len(curves) == 12

    rows = []
    for (bits, p, c, r) in curves:
        assert (r - 1) % 6 == 0
        facs = factorize(r - 1)
        divs = all_divisors(facs)
        best_d, best_cost = None, None
        for d in divs:
            cost = math.sqrt((r - 1) / (6.0 * d)) + math.sqrt(d)
            if best_cost is None or cost < best_cost:
                best_cost = cost
                best_d = d
        amgm_lb = 2.0 * (((r - 1) / 6.0) ** 0.25)
        assert best_cost >= amgm_lb - 1e-9
        g6_only = math.sqrt(r / 6.0)
        rows.append({
            "bits": bits, "p": p, "c": c, "r": r,
            "num_divisors": len(divs),
            "opt_d": best_d,
            "opt_cheon_cost": round(best_cost, 2),
            "amgm_lb": round(amgm_lb, 2),
            "ratio_to_amgm": round(best_cost / amgm_lb, 4),
            "gain_over_g6_only": round(g6_only / best_cost, 2),
        })

    out = {
        "ok": True,
        "curves_certified": len(rows),
        "all_r_mod_6_eq_1": True,
        "all_ge_amgm_lb": True,
        "min_ratio_to_amgm": min(row["ratio_to_amgm"] for row in rows),
        "max_gain_over_g6_only": max(row["gain_over_g6_only"] for row in rows),
        "no_sub_sqrt_general_claim": True,
        "rows": rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

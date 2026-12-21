#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 live experiment & verifier for T-2751 (embedding-degree lower tail)."""
import json
import math
import random
import time

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    if n < 2:
        return False
    for p in MR_BASES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in MR_BASES:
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


def factor_int(n):
    fs = {}
    while (n & 1) == 0:
        fs[2] = fs.get(2, 0) + 1
        n >>= 1
    f = 3
    while f * f <= n:
        while n % f == 0:
            fs[f] = fs.get(f, 0) + 1
            n //= f
        f += 2
    if n > 1:
        fs[n] = fs.get(n, 0) + 1
    return fs


def tonelli(rhs, p):
    if rhs == 0:
        return 0
    if p % 4 == 3:
        return pow(rhs, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(rhs, q, p)
    r = pow(rhs, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    res = None
    cur = P
    while k:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def bsgs_prime_order(p, a, P):
    sq = math.isqrt(p) + 1
    hw = 2 * sq + 2
    M = math.isqrt(hw) + 1
    baby = {}
    cur = None
    for j in range(M + 1):
        if cur is not None:
            baby[cur[0]] = j
        cur = ec_add(cur, P, a, p)
    Q0 = ec_mul(p + 1, P, a, p)
    G = ec_mul(2 * M, P, a, p)
    Gn = None if G is None else (G[0], (-G[1]) % p)
    Kmax = hw // (2 * M) + 2
    hits = set()
    for sgn, step in ((1, G), (-1, Gn)):
        R = Q0 if sgn == 1 else ec_add(Q0, step, a, p)
        start_i = 0 if sgn == 1 else 1
        for i in range(start_i, Kmax + 1):
            base = (p + 1) + sgn * i * (2 * M)
            if R is None:
                hits.add(base)
            elif R[0] in baby:
                j = baby[R[0]]
                for c in (base - j, base + j):
                    if c > 0 and ec_mul(c, P, a, p) is None:
                        hits.add(c)
            R = ec_add(R, step, a, p)
    if len(hits) == 1:
        r = next(iter(hits))
        if r * r > 16 * p and is_prime(r) and (p + 1 - r) ** 2 <= 4 * p:
            return r
    return None


def exact_ord_mod(p, r):
    ord_v = r - 1
    fs = factor_int(ord_v)
    prod = 1
    for q, e in fs.items():
        prod *= q ** e
    assert prod == r - 1
    for q in fs:
        while ord_v % q == 0 and pow(p, ord_v // q, r) == 1:
            ord_v //= q
    assert pow(p, ord_v, r) == 1
    for q in factor_int(ord_v):
        assert pow(p, ord_v // q, r) != 1
    return ord_v


def wilson_ci95(k, n):
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    ctr = (p + z * z / (2.0 * n)) / den
    hw = (z / den) * math.sqrt(p * (1.0 - p) / n + z * z / (4.0 * n * n))
    return [round(ctr - hw, 5), round(ctr + hw, 5)]


def main():
    t0 = time.monotonic()
    rng = random.Random(0x5432373531454d42)
    seen_p = set()
    rows = []
    by_bits = {}
    cnt_hi = 0
    cnt_le20 = 0
    for bits in (16, 18, 20, 22):
        lo, hi = 1 << (bits - 1), (1 << bits) - 1
        got = 0
        b_hi = 0
        b_le20 = 0
        b_ratios = []
        while got < 15:
            p = rng.randrange(lo | 1, hi, 2)
            if p in seen_p or not is_prime(p):
                continue
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            P = None
            for _ in range(15):
                x = rng.randrange(p)
                rhs = (x * x * x + a * x + b) % p
                if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                    y = tonelli(rhs, p)
                    if (y * y) % p == rhs:
                        P = (x, y)
                        break
            if P is None:
                continue
            r = bsgs_prime_order(p, a, P)
            if r is None or r.bit_length() != bits:
                continue
            assert (P[1] ** 2 - (P[0] ** 3 + a * P[0] + b)) % p == 0
            assert ec_mul(r, P, a, p) is None
            k = exact_ord_mod(p, r)
            seen_p.add(p)
            is_hi = (10 * k >= r - 1)
            is_le20 = (k <= 20)
            if is_hi:
                cnt_hi += 1
                b_hi += 1
            if is_le20:
                cnt_le20 += 1
                b_le20 += 1
            b_ratios.append(k / (r - 1))
            rows.append([bits, p, r, k, round(k / (r - 1), 4)])
            got += 1
        by_bits[str(bits)] = {
            "n": 15,
            "hi": b_hi,
            "le20": b_le20,
            "min_k_ratio": round(min(b_ratios), 5),
            "median_k_ratio": round(sorted(b_ratios)[7], 5),
        }

    frac_hi = cnt_hi / 60.0
    ci = wilson_ci95(cnt_hi, 60)
    if frac_hi >= 0.80 and ci[0] > 0.65 and cnt_le20 == 0:
        verdict = "supports"
    elif frac_hi < 0.60 or cnt_le20 >= 3:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    out = {
        "task": "T-2751",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "curves_certified": 60,
        "cnt_ge_r1_10": cnt_hi,
        "frac_ge_r1_10": round(frac_hi, 5),
        "ci95": ci,
        "cnt_le_20": cnt_le20,
        "min_k": min(row[3] for row in rows),
        "min_k_ratio": round(min(row[4] for row in rows), 5),
        "by_bits": by_bits,
        "rows": rows,
        "verdict": verdict,
        "verify_s": round(time.monotonic() - t0, 3),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, f"JSON too big: {len(js)}"
    print("ECDLP_RESULT_JSON: " + js)


if __name__ == "__main__":
    main()

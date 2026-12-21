#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for T-2837: sextic-twist prime-order yield on j=0 curves."""
import json
import math
import time


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic for all n < 2^64
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p_3(p):
    """Solve 4p = a^2 + 3*b^2 with a, b > 0 and return all 3 positive pairs (t_k, b_k)."""
    assert p > 3 and p % 6 == 1
    r0 = tonelli_shanks(p - 3, p)
    if (r0 & 1) == 0:
        r0 = p - r0
    assert (r0 * r0 + 3) % (4 * p) == 0
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    q = rem // 3
    c = math.isqrt(q)
    assert c * c == q and b > 0 and c > 0
    # Identify the unique (L, 3M) pair with 3 | c, then derive all 3 sextic-twist pairs
    pairs = {(b, c)}
    u, v = b, c
    # Rotate by omega = (-1 + sqrt(-3))/2 and omega^2 in Z[omega]
    for _ in range(2):
        # (u + v*sqrt(-3))/2 * (-1 + sqrt(-3))/2 = ((-u - 3v) + (u - v)*sqrt(-3))/4
        nu = (-u - 3 * v) // 2
        nv = (u - v) // 2
        assert (-u - 3 * v) % 2 == 0 and (u - v) % 2 == 0
        u, v = nu, nv
        pairs.add((abs(u), abs(v)))
    assert len(pairs) == 3
    for tk, bk in pairs:
        assert tk * tk + 3 * bk * bk == 4 * p
    return sorted(pairs)


def brute_twist_orders(p):
    g = 2
    phi = p - 1
    fs = set()
    tmp = phi
    f = 2
    while f * f <= tmp:
        while tmp % f == 0:
            fs.add(f)
            tmp //= f
        f += 1
    if tmp > 1:
        fs.add(tmp)
    while any(pow(g, phi // q, p) == 1 for q in fs):
        g += 1
    out = []
    for k in range(6):
        b = pow(g, k, p)
        cnt = 1
        for x in range(p):
            rhs = (x * x * x + b) % p
            if rhs == 0:
                cnt += 1
            elif pow(rhs, (p - 1) // 2, p) == 1:
                cnt += 2
        out.append(cnt)
    return sorted(out)


def wilson_ci_95(k, n):
    z = 1.959963984540054
    p = k / n
    den = 1.0 + z * z / n
    mid = (p + z * z / (2.0 * n)) / den
    half = z * math.sqrt((p * (1.0 - p) + z * z / (4.0 * n)) / n) / den
    return [round(max(0.0, mid - half), 5), round(min(1.0, mid + half), 5)]


def main():
    t0 = time.monotonic()
    # Cross-check Cornacchia twist orders against exhaustive brute-force point counts
    for p in (7, 13, 19, 31, 37, 43):
        pairs = cornacchia_4p_3(p)
        orders = sorted([p + 1 - tk for tk, _ in pairs] + [p + 1 + tk for tk, _ in pairs])
        assert orders == brute_twist_orders(p)

    lo, hi = 100000, 120000
    primes = [p for p in range(lo, hi + 1) if p % 6 == 1 and is_prime(p)]
    admits_prime = 0
    total_prime_twists = 0
    hist = {i: 0 for i in range(7)}
    examples = []
    first_verified_bf = False

    for p in primes:
        pairs = cornacchia_4p_3(p)
        ts = [tk for tk, _ in pairs]
        assert sum(tk * tk for tk in ts) == 6 * p
        orders = [p + 1 - tk for tk in ts] + [p + 1 + tk for tk in ts]
        assert sum(orders) == 6 * (p + 1)
        if not first_verified_bf:
            assert sorted(orders) == brute_twist_orders(p)
            first_verified_bf = True
        n_prime_ord = sum(1 for o in orders if is_prime(o))
        hist[n_prime_ord] += 1
        total_prime_twists += n_prime_ord
        if n_prime_ord >= 1:
            admits_prime += 1
            if len(examples) < 5:
                examples.append({"p": p, "orders": sorted(orders), "prime_orders": sorted(o for o in orders if is_prime(o))})

    n_p = len(primes)
    frac = admits_prime / n_p
    ci = wilson_ci_95(admits_prime, n_p)
    threshold = 0.35
    verdict = "supports" if frac >= threshold else "refutes"

    out = {
        "task": "T-2837",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "range": [lo, hi],
        "primes_p1_mod6": n_p,
        "primes_with_prime_order_twist": admits_prime,
        "admit_frac": round(frac, 5),
        "wilson95_ci": ci,
        "threshold": threshold,
        "verdict": verdict,
        "total_twists": 6 * n_p,
        "total_prime_order_twists": total_prime_twists,
        "per_twist_prime_frac": round(total_prime_twists / (6 * n_p), 5),
        "count_histogram": hist,
        "bruteforce_cross_checks_ok": True,
        "examples": examples,
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000
    print(js)


if __name__ == "__main__":
    main()

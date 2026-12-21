#!/usr/bin/env python3
"""Measure B-smooth orders of split 2-torsion auxiliary curves."""

import json
import math
import random
import sys
import time

SEED = 36762026
U_VALUES = (2.0, 2.5, 3.0)
BASELINE = {2.0: 2589, 2.5: 1167, 3.0: 473}


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    # Deterministic for n < 2^32.
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 7, 61):
        if a % n == 0:
            continue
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


def primes_from_seed(rng):
    out = []
    for bits, count in ((24, 20), (28, 20)):
        got = 0
        lo = 1 << (bits - 1)
        hi = (1 << bits) - 1
        while got < count:
            cand = rng.randrange(lo, hi + 1) | 1
            if cand < lo:
                cand += 2
            if cand <= hi and is_prime(cand):
                out.append(cand)
                got += 1
    return out


def inv_mod(a, p):
    return pow(a % p, p - 2, p)


def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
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
    r = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
            if i == m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def point_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = ((3 * x1 * x1 + a) * inv_mod(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * inv_mod(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def point_mul(k, P, a, p):
    if k < 0:
        if P is None:
            return None
        return point_mul(-k, (P[0], (-P[1]) % p), a, p)
    R = None
    while k:
        if k & 1:
            R = point_add(R, P, a, p)
        P = point_add(P, P, a, p)
        k >>= 1
    return R


def random_point(rng, a, b, p):
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = tonelli(rhs, p)
        if y is None:
            continue
        if y == 0 and rng.randrange(2) == 0:
            y = 0
        elif rng.randrange(2) == 1:
            y = (-y) % p
        return (x, y)


def sample_curve(rng, p):
    while True:
        e1 = rng.randrange(p)
        e2 = rng.randrange(p)
        e3 = (-e1 - e2) % p
        if len({e1, e2, e3}) < 3:
            continue
        a = (e1 * e2 + e1 * e3 + e2 * e3) % p
        b = (-e1 * e2 * e3) % p
        disc = (4 * a * a * a + 27 * b * b) % p
        if disc == 0:
            continue
        return a, b, (e1, e2, e3)


def trace_candidates(P, a, p, r, s):
    """Return traces t in [-s, s] with t*P = (r+1)*P."""
    target = point_mul(r + 1, P, a, p)
    # Baby steps j*P for j = 0..m-1, giant steps of m*P.
    width = 2 * s + 1
    m = math.isqrt(width) + 1
    baby = {}
    R = None
    for j in range(m):
        baby.setdefault(R, j)
        R = point_add(R, P, a, p)
    step = point_mul(m, P, a, p)
    # t = -s + i  <=>  i*P = target + s*P, i in [0, 2s]
    want = point_add(target, point_mul(s, P, a, p), a, p)
    found = []
    giant = None
    max_i = (2 * s) // m + 2
    for i in range(max_i + 1):
        # want - giant = j*P
        if giant is None:
            need = want
        else:
            gx, gy = giant
            need = point_add(want, (gx, (-gy) % p), a, p)
        if need in baby:
            t = -s + i * m + baby[need]
            if -s <= t <= s and point_mul(t, P, a, p) == target:
                found.append(t)
        giant = point_add(giant, step, a, p)
    return sorted(set(found))


def factorize(n):
    n = abs(n)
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


def point_order(P, N, a, p):
    if P is None:
        return 1
    order = N
    for q in factorize(N):
        while order % q == 0 and point_mul(order // q, P, a, p) is None:
            order //= q
    return order


def lcm(a, b):
    return abs(a * b) // math.gcd(a, b)


def curve_order(rng, a, b, p):
    r = p
    s = math.isqrt(4 * r)  # floor(2*sqrt(r)) because isqrt(4r) = floor(2*sqrt(r))
    # Confirm: floor(2*sqrt(r)) == isqrt(4*r) for integer r.
    hasselen = 2 * s + 1
    for _attempt in range(40):
        P = random_point(rng, a, b, p)
        cands = trace_candidates(P, a, p, r, s)
        if len(cands) != 1:
            continue
        t = cands[0]
        N = r + 1 - t
        if point_mul(N, P, a, p) is not None:
            continue
        ordP = point_order(P, N, a, p)
        for _ in range(30):
            Pp = random_point(rng, a, b, p)
            if point_mul(N, Pp, a, p) is not None:
                continue
            ordPp = point_order(Pp, N, a, p)
            if lcm(ordP, ordPp) > hasselen:
                return N, P, Pp, ordP, ordPp, t
        # N kills P, but second point search failed; try another P.
    raise RuntimeError("order certificate failed")


def largest_prime_factor(n):
    n = abs(n)
    last = 1
    d = 2
    while d * d <= n:
        while n % d == 0:
            last = d
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        last = n
    return last


def scaled_bounds(r, s):
    lo_h = r + 1 - s
    hi_h = r + 1 + s
    # integers m with lo_h <= 4*m <= hi_h
    lo = -(-lo_h // 4)  # ceil
    hi = hi_h // 4
    return lo, hi


def primes_upto(n):
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            sieve[i * i : n + 1 : i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i in range(2, n + 1) if sieve[i]]


def smooth_density(lo, hi, B, prime_list):
    if hi < lo:
        return 0.0, 0, 0
    span = hi - lo + 1
    remaining = list(range(lo, hi + 1))
    for p in prime_list:
        if p > B:
            break
        start = ((lo + p - 1) // p) * p
        for m in range(start, hi + 1, p):
            idx = m - lo
            while remaining[idx] % p == 0:
                remaining[idx] //= p
    smooth = sum(1 for x in remaining if x == 1)
    return smooth / span, smooth, span


def valuation2(n):
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def main():
    t0 = time.time()
    rng = random.Random(SEED)
    primes = primes_from_seed(rng)
    assert len(primes) == 40
    assert all(is_prime(r) for r in primes)
    orders = []
    valuations = {}
    for r in primes:
        s = math.isqrt(4 * r)
        for _ in range(200):
            a, b, roots = sample_curve(rng, r)
            N, P, Pp, ordP, ordPp, t = curve_order(rng, a, b, r)
            if N % 4 != 0:
                raise RuntimeError("order not divisible by 4")
            if not (r + 1 - s <= N <= r + 1 + s):
                raise RuntimeError("order outside Hasse interval")
            if point_mul(N, P, a, r) is not None or point_mul(N, Pp, a, r) is not None:
                raise RuntimeError("certificate failed")
            orders.append((r, N))
            v = valuation2(N)
            valuations[v] = valuations.get(v, 0) + 1
    if len(orders) != 8000:
        raise RuntimeError("wrong sample size")

    max_B = max(integer_floor_root(r, 2.0) for r in primes)
    prime_list = primes_upto(max_B)
    orders_by_prime = {r: [] for r in primes}
    for r, N in orders:
        orders_by_prime[r].append(N)

    results = {"seed": SEED, "n": 8000, "primes": primes, "u": {}}
    for u in U_VALUES:
        k4 = 0
        densities = []
        for r in primes:
            B = integer_floor_root(r, u)
            s = math.isqrt(4 * r)
            lo, hi = scaled_bounds(r, s)
            dens, smooth, span = smooth_density(lo, hi, B, prime_list)
            densities.append(dens)
            for N in orders_by_prime[r]:
                if largest_prime_factor(N) <= B:
                    k4 += 1
        P4 = sum(densities) / 40.0
        expected = 8000.0 * P4
        var = 8000.0 * P4 * (1.0 - P4)
        z = (k4 - expected) / math.sqrt(var) if var > 0 else float("inf")
        results["u"][str(u)] = {
            "k4": k4,
            "P4": P4,
            "z": z,
            "gain": k4 / BASELINE[u],
            "baseline": BASELINE[u],
        }

    zs = [results["u"][str(u)]["z"] for u in U_VALUES]
    gain3 = results["u"]["3.0"]["gain"]
    if any(z <= -3 for z in zs):
        outcome = "refutes"
    elif all(-2 <= z <= 3 for z in zs) and gain3 >= 1.05:
        outcome = "supports"
    else:
        outcome = "inconclusive"
    results["outcome"] = outcome
    results["valuations"] = {str(k): valuations[k] for k in sorted(valuations)}
    results["elapsed_s"] = time.time() - t0
    results["no_sub_sqrt_claim"] = True
    summary = {
        "ok": True,
        "seed": SEED,
        "n": 8000,
        "outcome": outcome,
        "k4": {str(u): results["u"][str(u)]["k4"] for u in U_VALUES},
        "P4": {str(u): results["u"][str(u)]["P4"] for u in U_VALUES},
        "z": {str(u): results["u"][str(u)]["z"] for u in U_VALUES},
        "gain": {str(u): results["u"][str(u)]["gain"] for u in U_VALUES},
        "valuations": results["valuations"],
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(results, indent=2))
    print("ECDLP_RESULT_JSON:" + json.dumps(summary, separators=(",", ":")))
    return results


def integer_floor_root(r, u):
    # B = floor(r^(1/u)) for u in {2, 5/2, 3}
    if u == 2.0:
        return math.isqrt(r)
    if u == 3.0:
        # integer cube root
        lo, hi = 1, 1 << ((r.bit_length() + 2) // 3 + 1)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if mid * mid * mid <= r:
                lo = mid
            else:
                hi = mid - 1
        return lo
    if u == 2.5:
        # floor(r^(2/5)) because 1/2.5 = 2/5. Check x^5 <= r^2.
        target = r * r
        lo, hi = 1, 1 << ((target.bit_length() + 4) // 5 + 1)
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if mid ** 5 <= target:
                lo = mid
            else:
                hi = mid - 1
        return lo
    raise ValueError(u)


if __name__ == "__main__":
    main()

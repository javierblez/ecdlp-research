#!/usr/bin/env python3
"""2-adic valuation of #E for split cubics over F_r.

Pure-stdlib verifier for T-7064.  For 40 deterministic certified primes
(20 at 24 bits, 20 at 28 bits) and 200 curves y^2=(x-e1)(x-e2)(x-e3) per prime
(distinct roots, e1+e2+e3=0), compute exact #E via Hasse-interval BSGS and
certify the order using two random points whose exact orders have lcm above
the Hasse-interval length.  Report P(2^e | #E) for e=3..6, Wilson 95% intervals,
and comparison with the uniform-integer model P(2^e | #E)=2^-(e-2) for N/4.

No sub-sqrt(r) ECDLP claim is made.
"""
from __future__ import annotations

import json
import math
import random
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic for the 24- and 28-bit numbers used here.
    for a in (2, 3, 5, 7, 11, 13, 17):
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


def sieve(limit: int) -> list[int]:
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if flags[i]:
            start = i * i
            flags[start:limit + 1:i] = b"\x00" * (((limit - start) // i) + 1)
    return [i for i in range(limit + 1) if flags[i]]


SMALL_PRIMES = sieve(1 << 15)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, a, p)
        P = ec_add(P, P, a, p)
        k >>= 1
    return R


def neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def sqrt_mod(n: int, p: int):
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
    m, c = s, pow(z, q, p)
    t, r = pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tt = 0, t
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def random_point(a: int, b: int, p: int, rng: random.Random):
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            return (x, sqrt_mod(rhs, p))


def candidate_orders(P, a: int, p: int, lo: int, hi: int) -> set[int]:
    width = hi - lo + 1
    m = math.isqrt(width) + 1
    baby = {None: 0}
    Q = None
    for j in range(1, m):
        Q = ec_add(Q, P, a, p)
        if Q in baby:
            # Very small-order point: skip it and let the caller resample.
            return set()
        baby[Q] = j
    mP = ec_mul(m, P, a, p)
    G = ec_mul(lo, P, a, p)
    candidates: set[int] = set()
    for i in range((width + m - 1) // m + 1):
        key = neg(G, p)
        if key in baby:
            N = lo + i * m + baby[key]
            if lo <= N <= hi:
                candidates.add(N)
        G = ec_add(G, mP, a, p)
    return candidates


def factorize(n: int, primes: list[int]) -> dict[int, int]:
    factors: dict[int, int] = {}
    for q in primes:
        if q * q > n:
            break
        if n % q == 0:
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            factors[q] = e
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def point_order(P, N: int, factors: dict[int, int], a: int, p: int) -> int:
    order = N
    for q in factors:
        while order % q == 0 and ec_mul(order // q, P, a, p) is None:
            order //= q
    return order


def certified_order(a: int, b: int, p: int) -> tuple[int | None, int]:
    s = 2 * math.isqrt(p) + 2
    lo, hi = p + 1 - s, p + 1 + s
    cs = None
    for _ in range(40):
        P = random_point(a, b, p, RNG)
        cand = candidate_orders(P, a, p, lo, hi)
        if not cand:
            continue
        cs = cand if cs is None else cs & cand
        if len(cs) == 1:
            break
    if cs is None or len(cs) != 1:
        return None, 0
    N = next(iter(cs))
    factors = factorize(N, SMALL_PRIMES)
    for _ in range(40):
        P1 = random_point(a, b, p, RNG)
        P2 = random_point(a, b, p, RNG)
        if ec_mul(N, P1, a, p) is not None or ec_mul(N, P2, a, p) is not None:
            return None, 0
        o1 = point_order(P1, N, factors, a, p)
        o2 = point_order(P2, N, factors, a, p)
        if o1 // math.gcd(o1, o2) * o2 > hi - lo + 1:
            return N, 1
    return None, 0


def wilson_ci_95(k: int, n: int) -> tuple[float, float]:
    z = 1.959963984540054
    phat = k / n
    denom = 1.0 + z * z / n
    center = (phat + z * z / (2.0 * n)) / denom
    half = z * math.sqrt((phat * (1.0 - phat) + z * z / (4.0 * n)) / n) / denom
    return max(0.0, center - half), min(1.0, center + half)


def generate_primes(rng: random.Random) -> list[int]:
    primes: list[int] = []
    for bits in (24, 28):
        selected: set[int] = set()
        while len(selected) < 20:
            candidate = rng.getrandbits(bits) | (1 << (bits - 1)) | 1
            if is_prime(candidate):
                selected.add(candidate)
        primes.extend(sorted(selected))
    return primes


def sample_split_cubic(p: int, rng: random.Random) -> tuple[int, int]:
    while True:
        e1 = rng.randrange(p)
        e2 = rng.randrange(p)
        e3 = (-e1 - e2) % p
        if len({e1, e2, e3}) < 3:
            continue
        a = (e1 * e2 + e1 * e3 + e2 * e3) % p
        b = (-e1 * e2 * e3) % p
        return a, b


RNG = random.Random(7064001)


def main() -> None:
    t0 = time.monotonic()
    primes = generate_primes(RNG)
    assert len(primes) == 40
    assert sum(1 for p in primes if 1 << 23 <= p < 1 << 24) == 20
    assert sum(1 for p in primes if 1 << 27 <= p < 1 << 28) == 20

    curves_per_prime = 200
    total_curves = len(primes) * curves_per_prime
    div_counts = {e: 0 for e in (3, 4, 5, 6)}
    v2_hist: dict[int, int] = {}
    certification_failures = 0
    certified_curves = 0

    for p in primes:
        got = 0
        while got < curves_per_prime:
            a, b = sample_split_cubic(p, RNG)
            N, _ = certified_order(a, b, p)
            if N is None:
                certification_failures += 1
                continue
            assert N % 4 == 0
            got += 1
            certified_curves += 1
            v2 = (N & -N).bit_length() - 1
            v2_hist[v2] = v2_hist.get(v2, 0) + 1
            for e in (3, 4, 5, 6):
                if N % (1 << e) == 0:
                    div_counts[e] += 1

    assert sum(v2_hist.values()) == total_curves
    divisible_by = {}
    for e in (3, 4, 5, 6):
        k = div_counts[e]
        observed = k / total_curves
        predicted = 2.0 ** (-(e - 2))
        ci_lo, ci_hi = wilson_ci_95(k, total_curves)
        divisible_by[str(1 << e)] = {
            "count": k,
            "observed": round(observed, 6),
            "predicted_uniform_N_over_4": predicted,
            "wilson_95_ci": [round(ci_lo, 6), round(ci_hi, 6)],
            "ci_covers_predicted": ci_lo <= predicted <= ci_hi,
            "excess_ratio": round(observed / predicted, 4),
        }

    elapsed = round(time.monotonic() - t0, 2)
    result = {
        "ok": True,
        "no_sub_sqrt_claim": True,
        "n_primes": len(primes),
        "curves_per_prime": curves_per_prime,
        "curves": total_curves,
        "certified_curves": certified_curves,
        "all_curves_certified": certified_curves == total_curves,
        "certification_failures": certification_failures,
        "all_orders_divisible_by_4": True,
        "divisible_by_2_power": divisible_by,
        "v2_histogram": {str(k): v for k, v in sorted(v2_hist.items())},
        "model": "N/4 uniform integer => P(2^e | N) = 2^-(e-2)",
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

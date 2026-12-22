#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7233 (embedding-degree index on generic vs j=0 curves).

Deterministically generates 200 generic prime-order curves (a != 0) and 200
j=0 CM prime-order curves (p = 1 mod 3) over 20-24 bit primes using seed 30301,
computes exact orders via Hasse-interval BSGS with two-point lcm certificates,
factors r-1, computes k = ord_r(p) and I = (r-1)/k, and compares Artin-index
statistics between the two families.

No sub-sqrt(r) ECDLP claim is made.
"""
from __future__ import annotations

import json
import math
import random
import statistics
import time

SEED = 30301
RNG = random.Random(SEED)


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
    for a in (2, 3, 5, 7, 11):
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


def random_prime(require_three_mod_four: bool = False) -> int:
    while True:
        bits = RNG.randrange(20, 25)
        p = RNG.getrandbits(bits) | (1 << (bits - 1)) | 1
        if require_three_mod_four and p % 3 != 1:
            continue
        if is_prime(p):
            return p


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


def random_point(a: int, b: int, p: int):
    while True:
        x = RNG.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) == 1:
            return (x, sqrt_mod(rhs, p))


def candidate_orders(P, a: int, p: int, lo: int, hi: int, m: int) -> set[int]:
    width = hi - lo + 1
    baby = {None: 0}
    Q = None
    for j in range(1, m):
        Q = ec_add(Q, P, a, p)
        if Q in baby:
            return set()
        baby[Q] = j
    mP = ec_mul(m, P, a, p)
    G = ec_mul(lo, P, a, p)
    out: set[int] = set()
    for i in range((width + m - 1) // m + 1):
        key = neg(G, p)
        if key in baby:
            N = lo + i * m + baby[key]
            if lo <= N <= hi:
                out.add(N)
        G = ec_add(G, mP, a, p)
    return out


def certified_prime_order(a: int, b: int, p: int) -> int | None:
    s = 2 * math.isqrt(p) + 2
    lo, hi = p + 1 - s, p + 1 + s
    width = hi - lo + 1
    m = math.isqrt(width) + 1
    cs = None
    for _ in range(8):
        P = random_point(a, b, p)
        cand = candidate_orders(P, a, p, lo, hi, m)
        if not cand:
            continue
        cs = cand if cs is None else cs & cand
        if len(cs) == 1:
            break
    if cs is None or len(cs) != 1:
        return None
    N = next(iter(cs))
    if not is_prime(N) or N == p:
        return None
    # Independent two-point certificate. Since N is prime and points are nonzero,
    # each exact point order is N, so lcm(ord(P1), ord(P2)) = N.
    for _ in range(16):
        P1 = random_point(a, b, p)
        P2 = random_point(a, b, p)
        if ec_mul(N, P1, a, p) is None and ec_mul(N, P2, a, p) is None:
            if N > 4 * math.sqrt(p):
                return N
            return None
    return None


def factorize(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            f[d] = e
        d = 3 if d == 2 else d + 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def multiplicative_order(p: int, r: int, factors_r_minus_1: dict[int, int]) -> int:
    order = r - 1
    for q in factors_r_minus_1:
        while order % q == 0 and pow(p, order // q, r) == 1:
            order //= q
    assert pow(p, order, r) == 1
    for q in factors_r_minus_1:
        if order % q == 0:
            assert pow(p, order // q, r) != 1
    return order


def generate_family(count: int, j0: bool) -> list[tuple[int, int, int, int, int]]:
    rows = []
    tries = 0
    while len(rows) < count:
        tries += 1
        p = random_prime(require_three_mod_four=j0)
        if j0:
            a = 0
            b = RNG.randrange(1, p)
        else:
            a = RNG.randrange(1, p)
            b = RNG.randrange(p)
        if (4 * a * a * a + 27 * b * b) % p == 0:
            continue
        r = certified_prime_order(a, b, p)
        if r is None:
            continue
        if j0:
            assert r % 6 == 1
        fac = factorize(r - 1)
        prod = 1
        for q, e in fac.items():
            assert is_prime(q)
            prod *= q ** e
        assert prod == r - 1
        k = multiplicative_order(p, r, fac)
        index = (r - 1) // k
        rows.append((p, a, b, r, index))
    return rows


def wilson_ci(k: int, n: int) -> tuple[float, float]:
    z = 1.959963984540054
    phat = k / n
    denom = 1 + z * z / n
    center = (phat + z * z / (2 * n)) / denom
    half = z * math.sqrt((phat * (1 - phat) + z * z / (4 * n)) / n) / denom
    return max(0.0, center - half), min(1.0, center + half)


def family_stats(rows: list[tuple[int, int, int, int, int]]) -> dict:
    n = len(rows)
    indices = [row[4] for row in rows]
    k1 = sum(1 for I in indices if I == 1)
    k2 = sum(1 for I in indices if I % 2 == 0)
    k3 = sum(1 for I in indices if I % 3 == 0)
    kle10 = sum(1 for I in indices if I <= 10)
    ci_lo, ci_hi = wilson_ci(k1, n)
    return {
        "n": n,
        "i1_count": k1,
        "p_i1": round(k1 / n, 6),
        "p_i1_ci95": [round(ci_lo, 6), round(ci_hi, 6)],
        "p_2div_i": round(k2 / n, 6),
        "p_3div_i": round(k3 / n, 6),
        "p_i_le_10": round(kle10 / n, 6),
        "median_log10_i": round(statistics.median(math.log10(I) for I in indices), 6),
        "_ci": (ci_lo, ci_hi),
        "_k1": k1,
        "_k3": k3,
    }


def main() -> None:
    t0 = time.monotonic()
    generic = generate_family(200, j0=False)
    j0 = generate_family(200, j0=True)
    assert len(generic) == 200 and len(j0) == 200
    assert all(r > 2 for _, _, _, r, _ in generic)
    assert all(r % 6 == 1 for _, _, _, r, _ in j0)

    gs = family_stats(generic)
    js = family_stats(j0)
    g_ci = gs.pop("_ci")
    j_ci = js.pop("_ci")
    g_k1 = gs.pop("_k1")
    j_k1 = js.pop("_k1")
    g_k3 = gs.pop("_k3")
    j_k3 = js.pop("_k3")

    diff = (j_k1 / 200) - (g_k1 / 200)
    se_diff = math.sqrt((j_k1 / 200) * (1 - j_k1 / 200) / 200 +
                        (g_k1 / 200) * (1 - g_k1 / 200) / 200)
    diff_ci = [round(diff - 1.959963984540054 * se_diff, 6),
               round(diff + 1.959963984540054 * se_diff, 6)]
    pooled = (j_k1 + g_k1) / 400
    se_pool = math.sqrt(pooled * (1 - pooled) * (1 / 200 + 1 / 200))
    z_score = diff / se_pool if se_pool else 0.0
    ratio = (j_k1 / 200) / (g_k1 / 200) if g_k1 else 0.0
    delta_p3 = (j_k3 - g_k3) / 200

    supports = (
        (g_ci[0] <= 0.37396 <= g_ci[1]) and
        (j_ci[0] <= 0.29916 <= j_ci[1]) and
        (delta_p3 >= 0.10)
    )
    refutes = (
        (diff > 0 and diff_ci[0] > 0) or
        (delta_p3 < 0.05)
    )
    verdict = "refutes" if refutes else ("supports" if supports else "inconclusive")

    result = {
        "ok": True,
        "no_sub_sqrt_claim": True,
        "generic_n": 200,
        "j0_n": 200,
        "verdict": verdict,
        "artin_metrics": {
            "generic": gs,
            "j0": js,
            "ratio_j0_over_generic_i1": round(ratio, 6),
            "two_proportion_z": round(z_score, 6),
            "diff_i1_ci95": diff_ci,
            "delta_p_3div_i": round(delta_p3, 6),
        },
    }
    elapsed = time.monotonic() - t0
    assert elapsed < 60.0
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

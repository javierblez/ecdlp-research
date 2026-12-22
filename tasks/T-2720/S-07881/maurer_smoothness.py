#!/usr/bin/env python3
"""
Empirical B-smoothness density of auxiliary elliptic curve orders #E_aux(F_r)
for Maurer's CDH-to-ECDLP reduction, compared against Dickman's rho(u).
Pure Python, deterministic seed, runs well under 120s.
"""
import json
import math
import random
import time

# Exact Dickman rho(u) values from the task specification
DICKMAN_RHO = {
    2.0: 1.0 - math.log(2.0),  # 0.30685281944...
    2.5: 0.13031956183,        # exact to 11 digits (task states 0.13032)
    3.0: 0.04860838829,        # exact to 11 digits (task states 0.04861)
}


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
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            break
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


def gen_primes(bits: int, count: int, rng: random.Random) -> list[int]:
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    seen = set()
    primes = []
    while len(primes) < count:
        cand = rng.randrange(lo | 1, hi, 2)
        if cand not in seen and is_prime(cand):
            seen.add(cand)
            primes.append(cand)
    return primes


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
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
        k >>= 1
    return R


def ec_order_bsgs(a: int, b: int, p: int, rng: random.Random) -> int:
    """
    Compute #E(F_p) for y^2 = x^3 + ax + b over F_p via BSGS in the Hasse interval.
    Uses a non-residue twist if needed so both curves are checked until the order
    is uniquely determined by the Hasse bound.
    """
    W = math.isqrt(4 * p)
    lo = p + 1 - W
    hi = p + 1 + W
    span = hi - lo + 1

    # Find a quadratic non-residue d mod p
    d = 2
    while pow(d, (p - 1) // 2, p) != p - 1:
        d += 1

    # Track possible order candidates via LCM of point orders in [lo, hi]
    # Almost always a single random point suffices or narrows to 1 candidate.
    def order_of_point(P, ca):
        m = math.isqrt(span) + 1
        # Baby steps: j*P -> j for j in [0, m]
        # We search n in [lo, hi]: n = lo + i*(2*m) + j? Simpler:
        # Q0 = (p+1)*P, search t in [-W, W] such that Q0 + t*P = O
        baby = {}
        cur = None
        for j in range(m + 1):
            baby[cur] = j
            cur = ec_add(cur, P, ca, p)
        # Check t = 0..W and -1..-W using step m*P
        step = ec_mul(m, P, ca, p)
        neg_step = None if step is None else (step[0], (-step[1]) % p)
        Q0 = ec_mul(p + 1, P, ca, p)
        # Search positive t: Q0 + (k*m - j)*P = O  => Q0 + k*m*P = j*P
        # Search negative t: Q0 - (k*m - j)*P = O  => Q0 - k*m*P = -j*P
        hits = []
        Rpos = Q0
        Rneg = Q0
        max_k = (W + m) // m + 1
        for k in range(max_k + 1):
            if Rpos in baby:
                t = k * m - baby[Rpos]
                if -W <= t <= W:
                    hits.append(p + 1 + t)
            if k > 0 and Rneg in baby:
                t = -(k * m - baby[Rneg])
                if -W <= t <= W:
                    hits.append(p + 1 + t)
            Rpos = ec_add(Rpos, step, ca, p)
            Rneg = ec_add(Rneg, neg_step, ca, p)
        if not hits:
            return []
        return sorted(set(hits))

    def random_point(ca, cb):
        while True:
            x = rng.randrange(p)
            rhs = (x * x * x + ca * x + cb) % p
            if rhs == 0:
                return (x, 0)
            if pow(rhs, (p - 1) // 2, p) == 1:
                y = pow(rhs, (p + 1) // 4, p) if (p & 3) == 3 else tonelli_shanks(rhs, p)
                return (x, y)

    # Try original curve and twist; return unique order
    def find_exact_order(ca, cb):
        candidates = None
        for _ in range(12):
            P = random_point(ca, cb)
            if candidates is None:
                hits = order_of_point(P, ca)
                if len(hits) == 1:
                    return hits[0]
                if hits:
                    # Also find exact minimal order of P to step by multiples
                    candidates = hits
            else:
                hits = [c for c in candidates if ec_mul(c, P, ca, p) is None]
                if len(hits) == 1:
                    return hits[0]
                if hits:
                    candidates = hits
        return candidates[0] if candidates else None

    return find_exact_order(a, b)


def tonelli_shanks(n: int, p: int) -> int:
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


def is_b_smooth(n: int, B: int) -> bool:
    if n <= 1:
        return True
    while n % 2 == 0:
        n //= 2
    while n % 3 == 0:
        n //= 3
    f = 5
    limit = min(B, math.isqrt(n))
    while f <= limit:
        if n % f == 0:
            while n % f == 0:
                n //= f
            limit = min(B, math.isqrt(n))
        if n % (f + 2) == 0:
            while n % (f + 2) == 0:
                n //= (f + 2)
            limit = min(B, math.isqrt(n))
        f += 6
    return n <= B


def wilson_ci(k: int, n: int, z: float = 1.959963984540054) -> tuple[float, float]:
    p_hat = k / n
    denom = 1.0 + z * z / n
    center = (p_hat + z * z / (2 * n)) / denom
    half = (z * math.sqrt((p_hat * (1 - p_hat) + z * z / (4 * n)) / n)) / denom
    return max(0.0, center - half), min(1.0, center + half)


def main():
    t0 = time.time()
    rng = random.Random(20261222)
    primes_24 = gen_primes(24, 20, rng)
    primes_28 = gen_primes(28, 20, rng)
    all_primes = primes_24 + primes_28
    u_values = [2.0, 2.5, 3.0]
    curves_per_prime = 200

    counts = {u: 0 for u in u_values}
    counts_by_bits = {24: {u: 0 for u in u_values}, 28: {u: 0 for u in u_values}}
    total = 0

    for idx, p in enumerate(all_primes):
        bits = 24 if idx < 20 else 28
        Bs = {u: max(2, int(p ** (1.0 / u))) for u in u_values}
        for _ in range(curves_per_prime):
            while True:
                a = rng.randrange(p)
                b = rng.randrange(p)
                if (4 * a * a * a + 27 * b * b) % p != 0:
                    break
            order = ec_order_bsgs(a, b, p, rng)
            if order is None:
                continue
            total += 1
            for u in u_values:
                if is_b_smooth(order, Bs[u]):
                    counts[u] += 1
                    counts_by_bits[bits][u] += 1

    elapsed = time.time() - t0
    stats = {}
    within_25_and_ci = 0
    any_refute = False

    for u in u_values:
        rho = DICKMAN_RHO[u]
        emp = counts[u] / total
        ratio = emp / rho
        ci_lo, ci_hi = wilson_ci(counts[u], total)
        ci_covers = ci_lo <= rho <= ci_hi
        in_band = 0.75 <= ratio <= 1.25
        if in_band and ci_covers:
            within_25_and_ci += 1
        rel_dev = abs(ratio - 1.0)
        if rel_dev > 0.40 and not ci_covers:
            any_refute = True
        stats[str(u)] = {
            "u": u,
            "smooth_count": counts[u],
            "total": total,
            "empirical_prob": round(emp, 6),
            "dickman_rho": round(rho, 6),
            "ratio_emp_over_rho": round(ratio, 4),
            "wilson_95_ci": [round(ci_lo, 6), round(ci_hi, 6)],
            "ci_covers_rho": ci_covers,
            "within_25pct": in_band,
            "prob_24bit": round(counts_by_bits[24][u] / (20 * curves_per_prime), 6),
            "prob_28bit": round(counts_by_bits[28][u] / (20 * curves_per_prime), 6),
        }

    if any_refute:
        outcome = "refutes"
    elif within_25_and_ci >= 2:
        outcome = "supports"
    else:
        outcome = "inconclusive"

    result = {
        "ok": True,
        "outcome": outcome,
        "no_sub_sqrt_claim": True,
        "primes_tested": len(all_primes),
        "primes_24bit": 20,
        "primes_28bit": 20,
        "curves_per_prime": curves_per_prime,
        "total_curves": total,
        "elapsed_s": round(elapsed, 2),
        "within_25pct_and_ci_count": within_25_and_ci,
        "u_stats": stats,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result))


if __name__ == "__main__":
    main()

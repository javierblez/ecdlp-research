#!/usr/bin/env python3
"""Self-contained pure-stdlib verifier for T-3676 (R270.1):
Measures B-smooth-order probability of 8,000 auxiliary elliptic curves E/F_r
with full rational 2-torsion (4 | #E) across 40 certified primes (20 at 24-bit,
20 at 28-bit) and compares against the exact sieved density P4(u) of multiples of 4."""

import json
import math
import random
import time

SEED = 27012026
BASELINE_COUNTS = {2.0: 2589, 2.5: 1167, 3.0: 473}

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    # Deterministic for all n < 3.3e24
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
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

def gen_primes(rng: random.Random, bits: int, count: int):
    lo = 1 << (bits - 1)
    hi = (1 << bits) - 1
    out = []
    seen = set()
    while len(out) < count:
        cand = rng.randrange(lo | 1, hi, 2)
        if cand > 3 and cand not in seen and is_prime(cand):
            seen.add(cand)
            out.append(cand)
    return out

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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)

def ec_mul(k, P, a, p):
    if k == 0 or P is None:
        return None
    if k < 0:
        k = -k
        P = (P[0], (-P[1]) % p)
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R

def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r

def rand_point(rng, a, b, p):
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None:
            if rng.getrandbits(1):
                y = (-y) % p
            return (x, y)

def factor_int(n):
    facs = {}
    d = 2
    while (n & 1) == 0:
        facs[2] = facs.get(2, 0) + 1
        n >>= 1
    d = 3
    while d * d <= n:
        while n % d == 0:
            facs[d] = facs.get(d, 0) + 1
            n //= d
        d += 2
    if n > 1:
        facs[n] = facs.get(n, 0) + 1
    return facs

def exact_order(P, mult, a, p):
    if P is None:
        return 1
    facs = factor_int(mult)
    ord_p = mult
    for q in facs:
        while ord_p % q == 0 and ec_mul(ord_p // q, P, a, p) is None:
            ord_p //= q
    return ord_p

def bsgs_order_mod4(P, a, p, lo, hi):
    """Find all N in [lo, hi] with 4 | N and [N]P = O via BSGS on [4]P."""
    lo4 = (lo + 3) // 4
    hi4 = hi // 4
    span = hi4 - lo4 + 1
    m = math.isqrt(span) + 1
    Q = ec_mul(4, P, a, p)
    if Q is None:
        return list(range(lo4 * 4, hi4 * 4 + 1, 4))
    # Baby steps: j*Q for j in [0, m)
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, Q, a, p)
    # Giant step: -m*Q
    step = ec_neg(cur, p)
    gamma = ec_neg(ec_mul(lo4, Q, a, p), p)
    hits = []
    for i in range(m + 2):
        if gamma in table:
            k = lo4 + i * m + table[gamma]
            if lo4 <= k <= hi4:
                hits.append(4 * k)
        gamma = ec_add(gamma, step, a, p)
    return sorted(set(hits))

def count_order_and_certify(rng, a, b, p):
    s = math.isqrt(4 * p)
    lo = p + 1 - s
    hi = p + 1 + s
    hasse_len = hi - lo + 1  # 2*s + 1
    # Find unique N in [lo, hi] with 4 | N, certified by two random points whose exact orders have lcm > hasse_len
    cands = None
    pts = []
    while True:
        P = rand_point(rng, a, b, p)
        if cands is None:
            cands = bsgs_order_mod4(P, a, p, lo, hi)
        else:
            cands = [N for N in cands if ec_mul(N, P, a, p) is None]
        pts.append(P)
        if len(cands) == 1:
            N = cands[0]
            # Certify with two random points P1, P2 whose exact orders have lcm > hasse_len
            for attempt in range(40):
                P1 = pts[0] if attempt == 0 else rand_point(rng, a, b, p)
                P2 = pts[1] if (attempt == 0 and len(pts) > 1) else rand_point(rng, a, b, p)
                assert ec_mul(N, P1, a, p) is None
                assert ec_mul(N, P2, a, p) is None
                o1 = exact_order(P1, N, a, p)
                o2 = exact_order(P2, N, a, p)
                L = (o1 // math.gcd(o1, o2)) * o2
                if L > hasse_len:
                    return N
            # Fallback if group is highly non-cyclic (e.g. Z/2 x Z/2 x ...): shouldn't happen for large primes
            # but try more pairs
            raise RuntimeError(f"Could not certify N={N} for p={p}")

def sieved_smooth_density_scaled(r: int, scale: int, B: int) -> float:
    """Exact sieved density of B-smooth integers in the scaled interval
    [ceil((r+1-s)/scale), floor((r+1+s)/scale)], s = floor(2*sqrt(r))."""
    s = math.isqrt(4 * r)
    lo_num = r + 1 - s
    hi_num = r + 1 + s
    A = (lo_num + scale - 1) // scale
    C = hi_num // scale
    length = C - A + 1
    assert length > 0
    # Sieve all primes up to B
    is_p = bytearray(b"\x01") * (B + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(B) + 1):
        if is_p[i]:
            is_p[i * i : B + 1 : i] = bytearray(len(range(i * i, B + 1, i)))
    primes = [i for i in range(2, B + 1) if is_p[i]]
    # Divide out prime powers <= B from [A..C]
    rem = list(range(A, C + 1))
    for q in primes:
        start = (-A) % q
        for idx in range(start, length, q):
            v = rem[idx]
            while v % q == 0:
                v //= q
            rem[idx] = v
    smooth = sum(1 for v in rem if v == 1)
    return smooth / length

def largest_prime_factor(n: int) -> int:
    facs = factor_int(n)
    return max(facs.keys()) if facs else 1

def main():
    t0 = time.time()
    rng = random.Random(SEED)
    primes_24 = gen_primes(rng, 24, 20)
    primes_28 = gen_primes(rng, 28, 20)
    all_primes = primes_24 + primes_28
    assert len(all_primes) == 40

    us = (2.0, 2.5, 3.0)
    k4 = {u: 0 for u in us}
    p4_sum = {u: 0.0 for u in us}
    v2_dist = {}
    total_curves = 0

    for p in all_primes:
        Bs = {}
        for u in us:
            B = int(p ** (1.0 / u))
            # Exact integer check for floor(p^(1/u)): adjust if float rounding off by 1
            if u == 2.0:
                B = math.isqrt(p)
            elif u == 3.0:
                while (B + 1) ** 3 <= p:
                    B += 1
                while B ** 3 > p:
                    B -= 1
            else:
                # u = 2.5 => B^5 <= p^2
                p2 = p * p
                while (B + 1) ** 5 <= p2:
                    B += 1
                while B ** 5 > p2:
                    B -= 1
            Bs[u] = B
            p4_sum[u] += sieved_smooth_density_scaled(p, 4, B)

        for _ in range(200):
            # Sample distinct e1, e2, e3 in F_p with e1 + e2 + e3 = 0
            while True:
                e1 = rng.randrange(p)
                e2 = rng.randrange(p)
                e3 = (-e1 - e2) % p
                if e1 != e2 and e1 != e3 and e2 != e3:
                    break
            a = (e1 * e2 + e1 * e3 + e2 * e3) % p
            b = (-e1 * e2 * e3) % p
            # Discriminant nonzero guaranteed since roots are distinct
            N = count_order_and_certify(rng, a, b, p)
            assert N % 4 == 0, f"4 does not divide N={N}"
            # v_2(N)
            v2 = 0
            tmp = N
            while (tmp & 1) == 0:
                v2 += 1
                tmp >>= 1
            v2_dist[v2] = v2_dist.get(v2, 0) + 1
            lpf = largest_prime_factor(N)
            for u in us:
                if lpf <= Bs[u]:
                    k4[u] += 1
            total_curves += 1

    assert total_curves == 8000
    P4 = {u: p4_sum[u] / 40.0 for u in us}
    z = {}
    gains = {}
    for u in us:
        mu = 8000.0 * P4[u]
        sd = math.sqrt(8000.0 * P4[u] * (1.0 - P4[u]))
        z[u] = (k4[u] - mu) / sd
        gains[u] = k4[u] / BASELINE_COUNTS[u]

    if all(-2.0 <= z[u] <= 3.0 for u in us) and gains[3.0] >= 1.05:
        verdict = "supports"
    elif any(z[u] <= -3.0 for u in us):
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    elapsed = round(time.time() - t0, 3)
    res = {
        "task": "T-3676",
        "seed": SEED,
        "primes_24_count": len(primes_24),
        "primes_28_count": len(primes_28),
        "total_curves": total_curves,
        "all_divisible_by_4": True,
        "k4": {str(u): k4[u] for u in us},
        "P4": {str(u): round(P4[u], 6) for u in us},
        "z": {str(u): round(z[u], 4) for u in us},
        "gain_over_random_baseline": {str(u): round(gains[u], 4) for u in us},
        "v2_distribution": {str(k): v2_dist[k] for k in sorted(v2_dist)},
        "verdict": verdict,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(res, sort_keys=True))

if __name__ == "__main__":
    main()

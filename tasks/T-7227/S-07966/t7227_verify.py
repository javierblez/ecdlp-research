#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7227 (Cheon (r-1)/(r+1) divisor-vulnerability census).

Deterministically generates 200 prime-order elliptic curves from seed 95603
(80 at 24 bits, 60 at 28 bits, 60 at 32 bits), certifies exact orders by
two-point BSGS, completely factors r-1 and r+1, enumerates all exact divisors,
and computes W_minus(r), W_plus(r), and W_joint(r).

No sub-sqrt(r) ECDLP claim without auxiliary inputs is made.
"""
from __future__ import annotations

import json
import math
import random
import statistics
import time

SEED = 95603
RNG = random.Random(SEED)


def sieve(limit: int) -> list[int]:
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if flags[i]:
            start = i * i
            flags[i * i:limit + 1:i] = b"\x00" * (((limit - start) // i) + 1)
    return [i for i in range(limit + 1) if flags[i]]


SMALL_PRIMES = sieve(70000)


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
    # Deterministic for the < 2^32 values used here.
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


def random_prime(bits: int) -> int:
    while True:
        p = RNG.getrandbits(bits) | (1 << (bits - 1)) | 1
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
    for _ in range(6):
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
    if not is_prime(N):
        return None
    # Independent two-point certificate; N is prime so nonzero points have order N.
    for _ in range(12):
        P1 = random_point(a, b, p)
        P2 = random_point(a, b, p)
        if ec_mul(N, P1, a, p) is None and ec_mul(N, P2, a, p) is None:
            if N > 4 * math.sqrt(p):
                return N
            return None
    return None


def factorize(n: int) -> dict[int, int]:
    f: dict[int, int] = {}
    rem = n
    for q in SMALL_PRIMES:
        if q * q > rem:
            break
        if rem % q == 0:
            e = 0
            while rem % q == 0:
                rem //= q
                e += 1
            f[q] = e
    if rem > 1:
        f[rem] = f.get(rem, 0) + 1
    return f


def divisors_from_factors(fac: dict[int, int], n: int) -> list[int]:
    divs = [1]
    for q, e in fac.items():
        powers = [1]
        for _ in range(e):
            powers.append(powers[-1] * q)
        divs = [d * pw for d in divs for pw in powers]
    assert len(divs) == math.prod(e + 1 for e in fac.values())
    assert all(n % d == 0 for d in divs)
    assert max(divs) == n
    return divs


def work_factors(r: int) -> tuple[float, float, float, int, int, int]:
    fac_minus = factorize(r - 1)
    fac_plus = factorize(r + 1)
    prod_minus = math.prod(q ** e for q, e in fac_minus.items())
    prod_plus = math.prod(q ** e for q, e in fac_plus.items())
    assert prod_minus == r - 1 and prod_plus == r + 1
    assert all(is_prime(q) for q in fac_minus) and all(is_prime(q) for q in fac_plus)
    divs_minus = divisors_from_factors(fac_minus, r - 1)
    divs_plus = divisors_from_factors(fac_plus, r + 1)
    w_minus = min(math.sqrt((r - 1) // d) + math.sqrt(d) for d in divs_minus)
    w_plus = min(math.sqrt((r + 1) // d) + d for d in divs_plus)
    lpf_minus = max(fac_minus)
    return w_minus, w_plus, min(w_minus, w_plus), len(divs_minus), len(divs_plus), lpf_minus


def percentile(sorted_vals: list[float], q: float) -> float:
    if len(sorted_vals) == 1:
        return sorted_vals[0]
    pos = (len(sorted_vals) - 1) * q / 100.0
    lo = int(math.floor(pos))
    hi = int(math.ceil(pos))
    frac = pos - lo
    return sorted_vals[lo] * (1 - frac) + sorted_vals[hi] * frac


def metric_block(values: list[float]) -> dict:
    sv = sorted(values)
    return {
        "median": round(statistics.median(sv), 6),
        "p10": round(percentile(sv, 10), 6),
        "p90": round(percentile(sv, 90), 6),
    }


def generate_curves() -> list[tuple[int, int, int, int, int]]:
    rows = []
    for bits, count in ((24, 80), (28, 60), (32, 60)):
        got = 0
        while got < count:
            p = random_prime(bits)
            while got < count:
                a = RNG.randrange(0, p)
                b = RNG.randrange(1, p)
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                r = certified_prime_order(a, b, p)
                if r is None:
                    continue
                assert is_prime(p) and is_prime(r)
                rows.append((bits, p, a, b, r))
                got += 1
                break
    return rows


def main() -> None:
    t0 = time.monotonic()
    curves = generate_curves()
    assert len(curves) == 200
    assert sum(1 for c in curves if c[0] == 24) == 80
    assert sum(1 for c in curves if c[0] == 28) == 60
    assert sum(1 for c in curves if c[0] == 32) == 60

    by_bits: dict[str, dict] = {}
    all_wm: list[float] = []
    all_wp: list[float] = []
    all_wj: list[float] = []
    all_plus_beats_minus = 0
    all_joint_le_quarter = 0
    quasi_count = 0
    quasi_improvements: list[float] = []

    for bits in (24, 28, 32):
        subset = [c for c in curves if c[0] == bits]
        wm_norm: list[float] = []
        wp_norm: list[float] = []
        wj_norm: list[float] = []
        plus_beats_minus = 0
        joint_le_quarter = 0
        for _, p, a, b, r in subset:
            wm, wp, wj, ndm, ndp, lpf = work_factors(r)
            sr = math.sqrt(r)
            wm_norm.append(wm / sr)
            wp_norm.append(wp / sr)
            wj_norm.append(wj / sr)
            if wp < wm:
                plus_beats_minus += 1
            if wj <= 0.25 * sr:
                joint_le_quarter += 1
            if 8 * lpf > r:
                quasi_count += 1
                quasi_improvements.append(wp / wm)
        all_wm.extend(wm_norm)
        all_wp.extend(wp_norm)
        all_wj.extend(wj_norm)
        all_plus_beats_minus += plus_beats_minus
        all_joint_le_quarter += joint_le_quarter
        n = len(subset)
        by_bits[str(bits)] = {
            "n": n,
            "W_minus_over_sqrt_r": metric_block(wm_norm),
            "W_plus_over_sqrt_r": metric_block(wp_norm),
            "W_joint_over_sqrt_r": metric_block(wj_norm),
            "plus_beats_minus_count": plus_beats_minus,
            "frac_plus_beats_minus": round(plus_beats_minus / n, 6),
            "joint_le_quarter_count": joint_le_quarter,
            "frac_joint_le_quarter": round(joint_le_quarter / n, 6),
        }

    result = {
        "ok": True,
        "no_sub_sqrt_without_aux_claim": True,
        "total_curves": 200,
        "frac_plus_beats_minus": round(all_plus_beats_minus / 200, 6),
        "plus_beats_minus_count": all_plus_beats_minus,
        "frac_joint_le_quarter": round(all_joint_le_quarter / 200, 6),
        "joint_le_quarter_count": all_joint_le_quarter,
        "by_bits": by_bits,
        "quasi_safe_subset": {
            "count": quasi_count,
            "median_W_plus_over_W_minus": round(statistics.median(quasi_improvements), 6) if quasi_improvements else None,
        },
        "overall": {
            "W_minus_over_sqrt_r": metric_block(all_wm),
            "W_plus_over_sqrt_r": metric_block(all_wp),
            "W_joint_over_sqrt_r": metric_block(all_wj),
        },
    }
    elapsed = time.monotonic() - t0
    assert elapsed < 90.0
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

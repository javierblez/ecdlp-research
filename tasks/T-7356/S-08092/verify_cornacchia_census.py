#!/usr/bin/env python3
"""Exhaustive pure-stdlib Cornacchia census for T-7356.

Scans ALL primes p == 1 (mod 6) in [2^18, 2^19).  For each prime:
  * solve 4p = A^2 + 27 B^2 by Cornacchia with A == 1 (mod 3), B > 0;
  * build the six sextic-twist traces t in {+/-A, +/-(A+9B)/2, +/-(A-9B)/2}
    and orders N = p + 1 - t;
  * verify sum N = 6(p+1) and 2*sum(m^2) = 12p for
    m in {A, (A+9B)/2, (A-9B)/2};
  * verify exactly two orders are 1 mod 6 and the other four are divisible
    by 2 or 3;
  * certify primality of the two eligible orders by deterministic
    Miller-Rabin (bases 2,3,5,7,11,13,17, sufficient for < 2^32),
    excluding anomalous r == p.

Output: one line "ECDLP_RESULT_JSON: {...}" with no_sub_sqrt_claim=true.
"""
import json
import math
import time
from hashlib import sha256

LO = 1 << 18
HI = 1 << 19
MR_BASES = (2, 3, 5, 7, 11, 13, 17)


def primes_in_interval(lo, hi):
    sieve = bytearray(b"\x01") * hi
    sieve[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(hi - 1) + 1):
        if sieve[i]:
            start = i * i
            sieve[start:hi:i] = b"\x00" * (((hi - 1 - start) // i) + 1)
    return [n for n in range(lo, hi) if sieve[n] and n % 6 == 1]


def mod_sqrt(n, p):
    """Tonelli-Shanks sqrt modulo odd prime p; returns None for non-residue."""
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
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r, t, c, m = r * b % p, t * b * b % p, b * b % p, i
    return r


def is_prime_mr(n, bases=MR_BASES):
    """Deterministic Miller-Rabin primality test (bases sufficient for <2^32)."""
    n = int(n)
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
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


def _cornacchia_step(m, d, r):
    """One Cornacchia Euclidean step; return (x, y) with x^2 + d*y^2 = m or None."""
    a, b = m, r % m
    while b and b * b > m:
        a, b = b, a % b
    if b == 0:
        return None
    x = b
    rem = m - x * x
    if rem < 0 or rem % d != 0:
        return None
    y2 = rem // d
    y = math.isqrt(y2)
    if y * y != y2:
        return None
    return x, y


def cornacchia_4p(p):
    """Solve 4p = A^2 + 27 B^2 with A == 1 mod 3 and B > 0, or return None."""
    m = 4 * p
    s = mod_sqrt(p - 3, p)  # s^2 == -3 mod p
    if s is None or (s * s + 3) % p != 0:
        return None
    rp = (3 * s) % p  # rp^2 == -27 mod p

    # Case 1: A, B are even, so p = (A/2)^2 + 27(B/2)^2.
    for cand in (rp, (p - rp) % p):
        if cand == 0:
            continue
        got = _cornacchia_step(p, 27, cand)
        if got is not None:
            x, y = got
            for sx in (x, -x):
                A, B = 2 * sx, 2 * y
                if B > 0 and A % 3 == 1 and A * A + 27 * B * B == m:
                    return A, B

    # Case 2: A, B are odd, so solve directly modulo 4p.
    for cand in (rp, (p - rp) % p):
        for off in range(4):
            r = cand + off * p
            if r % 2 == 0:
                continue
            if (r * r + 27) % m != 0:
                continue
            got = _cornacchia_step(m, 27, r)
            if got is None:
                continue
            x, y = got
            for sx in (x, -x):
                A, B = sx, y
                if B > 0 and A % 3 == 1 and A * A + 27 * B * B == m:
                    return A, B
    return None


def run_census(lo=LO, hi=HI):
    t0 = time.time()
    primes = primes_in_interval(lo, hi)
    corn_failures = []
    eligible_mod6_failures = []
    other_div_failures = []
    order_sum_failures = []
    trace_sq_failures = []
    eligible_total = 0
    eligible_prime_total = 0
    anomalous_count = 0
    primes_with_anomaly = 0
    hist = {0: 0, 1: 0, 2: 0}
    twin_pairs = []
    twin_count = 0
    prime_eligible_examples = []
    # Accumulators for cross-checks.
    order_sum_total = 0
    trace_sq_sum_total = 0
    for p in primes:
        rep = cornacchia_4p(p)
        if rep is None:
            corn_failures.append(p)
            continue
        A, B = rep
        m1 = A
        m2 = (A + 9 * B) // 2
        m3 = (A - 9 * B) // 2
        assert (A + 9 * B) % 2 == 0 and (A - 9 * B) % 2 == 0
        traces = (m1, -m1, m2, -m2, m3, -m3)
        orders = [p + 1 - t for t in traces]
        # Identity checks.
        if sum(orders) != 6 * (p + 1):
            order_sum_failures.append(p)
        if 2 * (m1 * m1 + m2 * m2 + m3 * m3) != 12 * p:
            trace_sq_failures.append(p)
        order_sum_total += sum(orders)
        trace_sq_sum_total += 2 * (m1 * m1 + m2 * m2 + m3 * m3)
        eligible = [N for N in orders if N % 6 == 1]
        others = [N for N in orders if N % 6 != 1]
        if len(eligible) != 2:
            eligible_mod6_failures.append(p)
        if any(not (N % 2 == 0 or N % 3 == 0) for N in others):
            other_div_failures.append(p)
        eligible_total += len(eligible)
        prime_orders_here = []
        anomaly_here = 0
        for N in eligible:
            if N == p:
                anomaly_here += 1
            elif is_prime_mr(N):
                prime_orders_here.append(N)
                eligible_prime_total += 1
        anomalous_count += anomaly_here
        if anomaly_here:
            primes_with_anomaly += 1
        k = len(prime_orders_here)
        hist[k] = hist.get(k, 0) + 1
        if k == 2:
            twin_count += 1
            twin_pairs.append({"p": p, "A": A, "B": B,
                               "r1": prime_orders_here[0],
                               "r2": prime_orders_here[1]})
        if k > 0 and len(prime_eligible_examples) < 5:
            prime_eligible_examples.append({"p": p, "A": A, "B": B,
                                            "prime_eligible_r": prime_orders_here})
    elapsed = round(time.time() - t0, 3)
    twin_sha = sha256(
        json.dumps(twin_pairs, separators=(",", ":"), sort_keys=True).encode()
    ).hexdigest()
    result = {
        "ok": True,
        "task": "T-7356",
        "no_sub_sqrt_claim": True,
        "interval": [LO, HI],
        "prime_count": len(primes),
        "mr_bases": list(MR_BASES),
        "cornacchia_failures": len(corn_failures),
        "cornacchia_failure_primes": corn_failures,
        "eligible_mod6_rule_failures": len(eligible_mod6_failures),
        "other_four_div_by_2_or_3_failures": len(other_div_failures),
        "order_sum_6p1_failures": len(order_sum_failures),
        "trace_square_12p_failures": len(trace_sq_failures),
        "eligible_candidates": eligible_total,
        "eligible_candidates_expected": 2 * len(primes),
        "prime_eligible_orders": eligible_prime_total,
        "anomalous_count": anomalous_count,
        "primes_with_anomaly": primes_with_anomaly,
        "primes_with_zero_prime_eligible_twists": hist.get(0, 0),
        "primes_with_one_prime_eligible_twist": hist.get(1, 0),
        "primes_with_two_prime_eligible_twists": hist.get(2, 0),
        "twin_pair_count": twin_count,
        "twin_pairs_first5": twin_pairs[:5],
        "twin_pairs_last3": twin_pairs[-3:],
        "twin_pairs_sha256": twin_sha,
        "prime_eligible_examples": prime_eligible_examples,
        "order_sum_total": order_sum_total,
        "trace_square_sum_total": trace_sq_sum_total,
        "elapsed_s": elapsed,
        "all_identity_checks_ok": (
            len(corn_failures) == 0
            and len(eligible_mod6_failures) == 0
            and len(other_div_failures) == 0
            and len(order_sum_failures) == 0
            and len(trace_sq_failures) == 0
            and eligible_total == 2 * len(primes)
        ),
    }
    if not result["all_identity_checks_ok"]:
        result["ok"] = False
    return result


if __name__ == "__main__":
    res = run_census()
    print("ECDLP_RESULT_JSON: " + json.dumps(res, separators=(",", ":"), sort_keys=True))

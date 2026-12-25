#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9263 (ECDLP.R420J0.H2):
6-twist order partition and exact mod-3 divisibility splitting.

Audits the first 50 primes p > 100000 with p = 1 mod 3.  For each p:
  - runs Cornacchia's algorithm for 4p = t^2 + 3 y^2, recovers (a,b)
    with p = a^2 - a b + b^2, t0=2a-b, t1=a+b, t2=-a+2b;
  - forms the six twist orders N_k = p+1 - s_k with
    s = (t0,t1,t2,-t0,-t1,-t2);
  - verifies N0+N2+N4 = N1+N3+N5 = 3(p+1), all six difference
    identities from ECDLP.R420J0.H2, and that exactly 3 of the six
    N_k are divisible by 3 and 3 are not.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import math
import sys
import time

SEED = 9263
START = 100000
N_PRIMES = 50


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return r if r * r % p == a else None
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c = s, pow(z, q, p)
    t, r = pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r if r * r % p == a else None


def cornacchia_4p(p):
    n = 4 * p
    rp = sqrt_mod(-3 % p, p)
    if rp is None:
        return None
    # CRT root r mod 4p with r = 1 mod 4, r = rp mod p.
    r = 1 + 4 * (((rp - 1) * pow(4, -1, p)) % p)
    a0, a1 = n, r
    while a1 * a1 >= n:
        a0, a1 = a1, a0 % a1
    x = a1
    rem = n - x * x
    if rem < 0 or rem % 3 != 0:
        return None
    y2 = rem // 3
    y = math.isqrt(y2)
    if y * y != y2:
        return None
    return x, y


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    candidate = START + 1
    if candidate % 2 == 0:
        candidate += 1
    while len(primes) < N_PRIMES:
        if candidate % 3 == 1 and is_prime_trial(candidate):
            primes.append(candidate)
        candidate += 2

    all_cornacchia = 0
    all_partition = 0
    all_split = 0
    all_diff = 0
    count_div3_total = 0
    count_nondiv3_total = 0
    per_prime_parts = []
    for p in primes:
        c = cornacchia_4p(p)
        if c is None:
            continue
        x, y = c
        if (x + y) % 2 != 0:
            y = -y
        a = (x + y) // 2
        b = y
        if a * a - a * b + b * b != p:
            violations += 1
            continue
        all_cornacchia += 1
        t0v = 2 * a - b
        t1v = a + b
        t2v = -a + 2 * b
        N0 = p + 1 - t0v
        N1 = p + 1 - t1v
        N2 = p + 1 - t2v
        N3 = p + 1 + t0v
        N4 = p + 1 + t1v
        N5 = p + 1 + t2v
        part_ok = (N0 + N2 + N4 == 3 * (p + 1) and
                   N1 + N3 + N5 == 3 * (p + 1))
        if part_ok:
            all_partition += 1
        else:
            violations += 1
        diff_ok = (
            N0 - N2 == 3 * (b - a) and
            N2 - N4 == -3 * b and
            N4 - N0 == 3 * a and
            N1 - N3 == -3 * a and
            N3 - N5 == 3 * (a - b) and
            N5 - N1 == 3 * b
        )
        if diff_ok:
            all_diff += 1
        else:
            violations += 1
        Ns = (N0, N1, N2, N3, N4, N5)
        div3 = sum(1 for N in Ns if N % 3 == 0)
        nondiv3 = 6 - div3
        count_div3_total += div3
        count_nondiv3_total += nondiv3
        if div3 == 3 and nondiv3 == 3:
            all_split += 1
        else:
            violations += 1
        per_prime_parts.append(f"{p}:{div3}/3")

    all_ok = (
        violations == 0
        and len(primes) == N_PRIMES
        and all_cornacchia == N_PRIMES
        and all_partition == N_PRIMES
        and all_diff == N_PRIMES
        and all_split == N_PRIMES
        and count_div3_total == 3 * N_PRIMES
        and count_nondiv3_total == 3 * N_PRIMES
    )
    out = {
        "task_id": "T-9263",
        "seed": SEED,
        "start": START,
        "primes_checked": len(primes),
        "first_prime": primes[0] if primes else 0,
        "last_prime": primes[-1] if primes else 0,
        "all_p_1_mod3_ok": all(p % 3 == 1 for p in primes),
        "all_prime_ok": all(is_prime_trial(p) for p in primes),
        "cornacchia_ok": all_cornacchia,
        "partition_sums_ok": all_partition,
        "difference_identities_ok": all_diff,
        "exact_3_vs_3_split_primes": all_split,
        "total_divisible_twists": count_div3_total,
        "total_nondivisible_twists": count_nondiv3_total,
        "first_5_prime_splits": ",".join(per_prime_parts[:5]),
        "all_checks_ok": all_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9263 in {elapsed:.3f}s; primes={len(primes)} "
        f"({primes[0]}..{primes[-1]}), cornacchia={all_cornacchia}, "
        f"partition={all_partition}, diff={all_diff}, split3v3={all_split}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

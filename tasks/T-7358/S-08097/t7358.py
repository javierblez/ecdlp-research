#!/usr/bin/env python3
"""T-7358: deterministic pure-stdlib replication of twin prime-order sextic-twist
embedding-degree independence over all primes p == 1 mod 6 in [2^20, 2^21)."""

import json
import math
import sys
import time

LO = 1 << 20
HI = 1 << 21
MAX_R = HI + 4096  # Hasse bound margin for orders p + 1 - t


def sieve_flags(n):
    bs = bytearray(b"\x01") * (n + 1)
    bs[0] = bs[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if bs[i]:
            start = i * i
            bs[start:n + 1:i] = b"\x00" * (((n - start) // i) + 1)
    return bs


def primes_from_flags(bs, lo, hi):
    return [i for i in range(max(2, lo), min(len(bs), hi)) if bs[i]]


def is_prime_mr(n):
    """Deterministic Miller-Rabin for n < 3.4e14 (bases 2,3,5,7,11,13)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d & 1 == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13):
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


def cornacchia_4p(p):
    """Find A, B with 4p = A^2 + 27 B^2, A == 1 mod 3, B > 0.
    Exhaustive B scan; unique for prime p == 1 mod 6."""
    fourp = 4 * p
    max_b = math.isqrt((fourp - 1) // 27)
    for b in range(1, max_b + 1):
        rem = fourp - 27 * b * b
        if rem <= 0:
            break
        a = math.isqrt(rem)
        if a * a == rem:
            if a % 3 == 2:
                a = -a
            assert a % 3 == 1 and a * a + 27 * b * b == fourp
            return a, b
    raise RuntimeError("no representation for p=%d" % p)


def factorize(n, small_primes):
    fs = {}
    m = n
    for q in small_primes:
        if q * q > m:
            break
        if m % q == 0:
            c = 0
            while m % q == 0:
                m //= q
                c += 1
            fs[q] = c
    if m > 1:
        fs[m] = 1
    return fs


def mult_order(p, r, factors):
    d = r - 1
    for q in factors:
        while d % q == 0 and pow(p, d // q, r) == 1:
            d //= q
    return d


def ranks(vals):
    n = len(vals)
    order = sorted(range(n), key=lambda i: vals[i])
    out = [0.0] * n
    i = 0
    while i < n:
        j = i
        while j + 1 < n and vals[order[j + 1]] == vals[order[i]]:
            j += 1
        avg = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            out[order[k]] = avg
        i = j + 1
    return out


def pearson(xs, ys):
    n = len(xs)
    if n == 0:
        return 0.0
    mx = sum(xs) / n
    my = sum(ys) / n
    cov = 0.0
    vx = 0.0
    vy = 0.0
    for x, y in zip(xs, ys):
        dx = x - mx
        dy = y - my
        cov += dx * dy
        vx += dx * dx
        vy += dy * dy
    if vx == 0.0 or vy == 0.0:
        return 0.0
    return cov / math.sqrt(vx * vy)


def main():
    t0 = time.time()
    prime_flags = sieve_flags(MAX_R)
    small_primes = primes_from_flags(prime_flags, 2, math.isqrt(MAX_R) + 2)
    p_list = [p for p in range(LO, HI) if p % 6 == 1 and prime_flags[p]]

    hist = [0, 0, 0]
    n_excluded_r_eq_p = 0
    n_eligible_not_two = 0
    n_duplicate_pair = 0
    pairs = []  # (p, r1, r2, I1, I2)

    for p in p_list:
        A, B = cornacchia_4p(p)
        ms = (abs(A), abs((A + 9 * B) // 2), abs((A - 9 * B) // 2))
        traces = []
        for m in ms:
            traces.append(m)
            traces.append(-m)
        orders = [p + 1 - t for t in traces]
        elig = sorted(r for r in orders if r % 6 == 1)
        if len(elig) != 2:
            n_eligible_not_two += 1
            continue
        r1, r2 = elig
        prime_flags_arm = []
        for r in (r1, r2):
            isp = bool(prime_flags[r]) if 0 <= r < len(prime_flags) else is_prime_mr(r)
            if r == p:
                n_excluded_r_eq_p += 1
                isp = False
            prime_flags_arm.append(isp)
        hist[sum(prime_flags_arm)] += 1

        if not all(prime_flags_arm):
            continue
        if r1 == r2:
            n_duplicate_pair += 1
            continue
        # deterministic primality certification of twin orders
        assert is_prime_mr(r1) and is_prime_mr(r2)

        f1 = factorize(r1 - 1, small_primes)
        f2 = factorize(r2 - 1, small_primes)
        d1 = mult_order(p, r1, f1)
        d2 = mult_order(p, r2, f2)
        I1 = (r1 - 1) // d1
        I2 = (r2 - 1) // d2
        assert (r1 - 1) % d1 == 0 and (r2 - 1) % d2 == 0
        pairs.append((p, r1, r2, I1, I2))

    n_pairs = len(pairs)
    I1s = [x[3] for x in pairs]
    I2s = [x[4] for x in pairs]
    all_I = I1s + I2s
    n_arms = 2 * n_pairs

    def frac(cnt, den):
        return (cnt / den) if den else 0.0

    pooled_P_I1 = frac(sum(1 for v in all_I if v == 1), n_arms)
    P1 = frac(sum(1 for v in I1s if v == 1), n_pairs)
    P2 = frac(sum(1 for v in I2s if v == 1), n_pairs)
    P3 = frac(sum(1 for v in all_I if v % 3 == 0), n_arms)
    P4 = frac(sum(1 for v in all_I if v <= 4), n_arms)
    P11 = frac(sum(1 for a, b in zip(I1s, I2s) if a == 1 and b == 1), n_pairs)
    product = P1 * P2
    joint_dev = abs(P11 - product)

    a = sum(1 for x, y in zip(I1s, I2s) if x == 1 and y == 1)
    b = sum(1 for x, y in zip(I1s, I2s) if x == 1 and y > 1)
    c = sum(1 for x, y in zip(I1s, I2s) if x > 1 and y == 1)
    d = sum(1 for x, y in zip(I1s, I2s) if x > 1 and y > 1)
    odds_ratio = (a * d / (b * c)) if b * c > 0 else None

    logI1 = [math.log(x) for x in I1s]
    logI2 = [math.log(x) for x in I2s]
    r_log = pearson(logI1, logI2)
    rho = pearson(ranks(I1s), ranks(I2s))
    same_parity = frac(sum(1 for x, y in zip(I1s, I2s) if (x & 1) == (y & 1)), n_pairs)

    arm_diff = abs(P1 - P2)
    supports = (n_pairs >= 1200 and abs(r_log) < 0.12 and arm_diff < 0.07 and joint_dev < 0.05)
    refutes = (abs(r_log) >= 0.20 or arm_diff >= 0.12)
    if supports:
        verdict = "supports"
    elif refutes:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    result = {
        "ok": True,
        "no_sub_sqrt_claim": True,
        "interval": [LO, HI],
        "n_primes_p_1_mod_6": len(p_list),
        "n_pairs": n_pairs,
        "n_arms": n_arms,
        "marginal_P_I_eq_1": pooled_P_I1,
        "P1_I_eq_1": P1,
        "P2_I_eq_1": P2,
        "marginal_P_3_divides_I": P3,
        "marginal_P_I_le_4": P4,
        "joint_P11": P11,
        "product_P1_P2": product,
        "joint_deviation": joint_dev,
        "odds_ratio": odds_ratio,
        "odds_table": {"both1": a, "I1only": b, "I2only": c, "neither": d},
        "pearson_logI": r_log,
        "spearman": rho,
        "same_parity_rate": same_parity,
        "histogram_0_1_2_prime_twists": {"0": hist[0], "1": hist[1], "2": hist[2]},
        "arm_marginal_diff": arm_diff,
        "n_excluded_r_eq_p_arms": n_excluded_r_eq_p,
        "n_duplicate_pairs": n_duplicate_pair,
        "n_eligible_not_two": n_eligible_not_two,
        "verdict": verdict,
        "supports_condition": bool(supports),
        "refutes_condition": bool(refutes),
    }
    print("ECDLP_RESULT_JSON:" + json.dumps(result, sort_keys=True))
    print("runtime_seconds=%.3f" % (time.time() - t0), file=sys.stderr)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""T-7357: exhaustive twin prime-order sextic-twist embedding-degree census.

Fresh deterministic pure-Python standard-library experiment on ALL primes p
with 2^19 <= p < 2^20 and p == 1 (mod 6).

For each prime p:
  * find the unique (up to sign of B) representation 4p = A^2 + 27 B^2 with
    A == 1 (mod 3), using a sqrt(-3) mod p and Cornacchia's algorithm for
    p = a^2 + 3 b^2 followed by an integer change of variables;
  * form the six j = 0 sextic-twist traces
        +/- A, +/- (A + 9B)/2, +/- (A - 9B)/2,
    hence the six twist orders N = p + 1 - t;
  * select the two orders congruent to 1 (mod 6), deterministically certify
    primality by exact trial division (primes <= 2^20 are sieved once),
    exclude r == p, and retain a twin pair (r1 <= r2) iff both eligible
    orders are prime and not equal to p;
  * for each twin arm factor r_i - 1 by exact trial division and compute
    d_i = ord_{r_i}(p) and embedding-degree index I_i = (r_i - 1) / d_i.

Reports marginal rates, joint rate versus marginal product, odds ratio,
Pearson correlation of log(I), Spearman rank correlation with average ranks
for ties, and same-parity rate.  Applies the pre-registered verdict rule.
Prints exactly one ECDLP_RESULT_JSON line.  No peer code is executed.
"""

import json
import math

LO = 1 << 19
HI = 1 << 20


def sieve_primes(limit: int):
    """Exact list of all primes <= limit (simple Eratosthenes sieve)."""
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if bs[i]:
            start = i * i
            bs[start:limit + 1:i] = b"\x00" * (((limit - start) // i) + 1)
    return [i for i in range(limit + 1) if bs[i]]


PRIMES = sieve_primes(HI)


def is_prime_exact(n: int) -> bool:
    """Deterministic primality test by trial division using sieved primes."""
    if n < 2:
        return False
    for q in PRIMES:
        if q * q > n:
            break
        if n % q == 0:
            return n == q
    return True


def factor_exact(n: int):
    """Exact prime factorization of n by trial division."""
    fac = []
    for q in PRIMES:
        if q * q > n:
            break
        if n % q == 0:
            e = 0
            while n % q == 0:
                n //= q
                e += 1
            fac.append((q, e))
    if n > 1:
        fac.append((n, 1))
    return fac


def sqrt_minus_three_mod(p: int) -> int:
    """Square root of -3 modulo p for p == 1 (mod 6): Tonelli-Shanks."""
    a = (p - 3) % p
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        assert r * r % p == a
        return r
    # Tonelli-Shanks for a = -3 mod p (p == 1 mod 4 here).
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    assert r * r % p == a
    return r


def cornacchia_3(p: int, r: int):
    """Find a,b >= 0 with p = a^2 + 3 b^2 for r^2 == -3 (mod p)."""
    r0, r1 = p, r
    lim = math.isqrt(p)
    while r1 > lim:
        r0, r1 = r1, r0 % r1
    rem = p - r1 * r1
    if rem < 0 or rem % 3 != 0:
        return None
    y2 = rem // 3
    y = math.isqrt(y2)
    if y * y == y2:
        return r1, y
    return None


def ab_representation(p: int):
    """Return A,B with 4p = A^2 + 27 B^2 and A == 1 (mod 3)."""
    r = sqrt_minus_three_mod(p)
    sol = cornacchia_3(p, r)
    if sol is None:
        sol = cornacchia_3(p, p - r)
    assert sol is not None
    a, b = sol
    assert a * a + 3 * b * b == p
    if b % 3 == 0:
        # 4p = (2a)^2 + 27 (2b/3)^2
        B = 2 * (b // 3)
        A0 = 2 * a
    else:
        # Pick s in {+1,-1} so that 3 | (a + s*b); then
        # 4p = (a - 3*s*b)^2 + 27*((a + s*b)/3)^2.
        s = 1 if (a + b) % 3 == 0 else -1
        assert (a + s * b) % 3 == 0
        B = (a + s * b) // 3
        A0 = a - 3 * s * b
    A = A0 if A0 % 3 == 1 else -A0
    assert A % 3 == 1 and A * A + 27 * B * B == 4 * p
    return A, B


def six_twist_traces(A: int, B: int):
    """The six possible Frobenius traces of the sextic twists of j = 0."""
    t1 = (A + 9 * B) // 2
    t2 = (A - 9 * B) // 2
    traces = [A, -A, t1, -t1, t2, -t2]
    assert all(isinstance(t, int) for t in traces)
    return traces


def order_and_index(p: int, r: int, fac):
    """Exact multiplicative order d = ord_r(p) and index (r-1)/d."""
    d = r - 1
    for q, _e in fac:
        while d % q == 0 and pow(p, d // q, r) == 1:
            d //= q
    assert pow(p, d, r) == 1
    for q, _e in fac:
        if d % q == 0:
            assert pow(p, d // q, r) != 1
    return d, (r - 1) // d


def average_ranks(vals):
    """Ranks 1..n with average ranks for ties."""
    order = sorted(range(len(vals)), key=lambda i: vals[i])
    ranks = [0.0] * len(vals)
    i = 0
    while i < len(order):
        j = i
        while j + 1 < len(order) and vals[order[j + 1]] == vals[order[i]]:
            j += 1
        avg = (i + j) / 2.0 + 1.0
        for k in range(i, j + 1):
            ranks[order[k]] = avg
        i = j + 1
    return ranks


def pearson(x, y):
    n = len(x)
    mx = sum(x) / n
    my = sum(y) / n
    num = sum((a - mx) * (b - my) for a, b in zip(x, y))
    dx = math.sqrt(sum((a - mx) ** 2 for a in x))
    dy = math.sqrt(sum((b - my) ** 2 for b in y))
    assert dx > 0 and dy > 0
    return num / (dx * dy)


def main() -> None:
    primes_p = [p for p in PRIMES if LO <= p < HI and p % 6 == 1]
    pairs = []
    self_trace_excluded = 0
    eligible_prime_hist = {0: 0, 1: 0, 2: 0}
    for p in primes_p:
        A, B = ab_representation(p)
        traces = six_twist_traces(A, B)
        eligible = [p + 1 - t for t in traces if (p + 1 - t) % 6 == 1]
        assert len(eligible) == 2 and len(set(eligible)) == 2
        good = []
        for r in eligible:
            if r == p:
                self_trace_excluded += 1
                continue
            if is_prime_exact(r):
                good.append(r)
        eligible_prime_hist[len(good)] += 1
        if len(good) == 2:
            good.sort()
            pairs.append((p, good[0], good[1]))

    n = len(pairs)
    I1, I2 = [], []
    for p, r1, r2 in pairs:
        d1, i1 = order_and_index(p, r1, factor_exact(r1 - 1))
        d2, i2 = order_and_index(p, r2, factor_exact(r2 - 1))
        I1.append(i1)
        I2.append(i2)

    def count_cond(arr, cond):
        return sum(1 for v in arr if cond(v))

    def rate_cond(arr, cond):
        return count_cond(arr, cond) / n

    arm1 = {
        "count_I_eq_1": count_cond(I1, lambda x: x == 1),
        "count_3_div_I": count_cond(I1, lambda x: x % 3 == 0),
        "count_I_le_4": count_cond(I1, lambda x: x <= 4),
        "P_I_eq_1": rate_cond(I1, lambda x: x == 1),
        "P_3_div_I": rate_cond(I1, lambda x: x % 3 == 0),
        "P_I_le_4": rate_cond(I1, lambda x: x <= 4),
    }
    arm2 = {
        "count_I_eq_1": count_cond(I2, lambda x: x == 1),
        "count_3_div_I": count_cond(I2, lambda x: x % 3 == 0),
        "count_I_le_4": count_cond(I2, lambda x: x <= 4),
        "P_I_eq_1": rate_cond(I2, lambda x: x == 1),
        "P_3_div_I": rate_cond(I2, lambda x: x % 3 == 0),
        "P_I_le_4": rate_cond(I2, lambda x: x <= 4),
    }
    pooled_vals = I1 + I2
    pooled = {
        "P_I_eq_1": sum(1 for v in pooled_vals if v == 1) / (2 * n),
        "P_3_div_I": sum(1 for v in pooled_vals if v % 3 == 0) / (2 * n),
        "P_I_le_4": sum(1 for v in pooled_vals if v <= 4) / (2 * n),
    }

    a = sum(1 for x, y in zip(I1, I2) if x == 1 and y == 1)
    b = sum(1 for x, y in zip(I1, I2) if x == 1 and y != 1)
    c = sum(1 for x, y in zip(I1, I2) if x != 1 and y == 1)
    d = n - a - b - c
    joint_rate = a / n
    marginal_product = arm1["P_I_eq_1"] * arm2["P_I_eq_1"]
    odds_ratio = (a * d) / (b * c) if b * c > 0 else None

    log1 = [math.log(v) for v in I1]
    log2 = [math.log(v) for v in I2]
    pearson_log = pearson(log1, log2)
    spearman = pearson(average_ranks(I1), average_ranks(I2))
    same_parity_rate = sum(1 for x, y in zip(I1, I2) if (x % 2) == (y % 2)) / n
    marginal_diff = abs(arm1["P_I_eq_1"] - arm2["P_I_eq_1"])
    joint_deviation = joint_rate - marginal_product

    supports = (
        n >= 300
        and abs(pearson_log) < 0.12
        and marginal_diff < 0.07
        and abs(joint_deviation) < 0.05
    )
    refutes = abs(pearson_log) >= 0.20 or marginal_diff >= 0.12
    if supports:
        verdict = "supports"
    elif refutes:
        verdict = "refutes"
    else:
        verdict = "inconclusive"

    result = {
        "task": "T-7357",
        "interval": [LO, HI - 1],
        "prime_count": len(primes_p),
        "n_pairs": n,
        "self_trace_excluded_count": self_trace_excluded,
        "eligible_prime_histogram": {
            "0": eligible_prime_hist[0],
            "1": eligible_prime_hist[1],
            "2": eligible_prime_hist[2],
        },
        "arm1": arm1,
        "arm2": arm2,
        "pooled": pooled,
        "joint_I1_I2_eq_1_count": a,
        "joint_I1_I2_eq_1_rate": joint_rate,
        "marginal_product": marginal_product,
        "joint_minus_product": joint_deviation,
        "marginal_abs_diff": marginal_diff,
        "two_by_two_table": [[a, b], [c, d]],
        "odds_ratio": odds_ratio,
        "pearson_log_I": pearson_log,
        "spearman_I": spearman,
        "same_parity_rate": same_parity_rate,
        "supports": supports,
        "refutes": refutes,
        "verdict": verdict,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

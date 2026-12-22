#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7234 (Koblitz/Lang-Trotter 18-bit census).

Generates the exact 3,000 consecutive primes p > 2^18, computes certified exact
orders of four fixed elliptic curves (three non-CM, one j=0 CM) via BSGS over
the Hasse interval, and reports Koblitz prime-order counts, GL_2 divisibility
frequencies, anomalous/supersingular counts, and E4 CM checks.

No sub-sqrt(r) ECDLP claim is made.
"""
from __future__ import annotations

import json
import math
import random
import time

RNG = random.Random(7234001)


def sieve(limit: int) -> list[int]:
    flags = bytearray([1]) * (limit + 1)
    flags[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if flags[i]:
            start = i * i
            flags[i * i:limit + 1:i] = b"\x00" * (((limit - start) // i) + 1)
    return [i for i in range(limit + 1) if flags[i]]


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


def brute_force_order(a: int, b: int, p: int) -> int:
    total = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return total


def certified_order(a: int, b: int, p: int, lo: int, hi: int, m: int) -> int:
    cs = None
    lcm_order = 1
    stable = 0
    prev_cs = None
    prev_lcm = None
    for _ in range(40):
        P = random_point(a, b, p)
        cand = candidate_orders(P, a, p, lo, hi, m)
        if not cand:
            continue
        cs = cand if cs is None else cs & cand
        if len(cand) >= 2:
            g = 0
            for v in cand:
                g = math.gcd(g, v)
            lcm_order = lcm_order // math.gcd(lcm_order, g) * g
        if len(cs) == 1:
            break
        if cs == prev_cs and lcm_order == prev_lcm:
            stable += 1
            if stable >= 6:
                break
        else:
            stable = 0
        prev_cs, prev_lcm = cs, lcm_order
    N = None
    if cs is not None and len(cs) == 1:
        N = next(iter(cs))
    elif cs:
        # If the exponent is below the Hasse width, use the elliptic-curve
        # invariant-factor constraint n1 | n2 and n1 | (p - 1).
        valid = []
        for candidate in cs:
            if candidate % lcm_order:
                continue
            n1 = candidate // lcm_order
            if lcm_order % n1 == 0 and (p - 1) % n1 == 0:
                valid.append(candidate)
        if len(valid) == 1:
            N = valid[0]
    if N is None:
        N = brute_force_order(a, b, p)
    for _ in range(8):
        P1 = random_point(a, b, p)
        P2 = random_point(a, b, p)
        if ec_mul(N, P1, a, p) is None and ec_mul(N, P2, a, p) is None:
            return N
    raise RuntimeError(f"certificate failed for p={p}, a={a}, b={b}")


def main() -> None:
    t0 = time.monotonic()
    all_primes = sieve(400000)
    primes = [p for p in all_primes if p > 262144][:3000]
    assert len(primes) == 3000
    assert primes[0] == 262147 and all(is_prime(p) for p in primes)

    names = ["E1", "E2", "E3", "E4"]
    coeffs = [(-1, 1), (1, 1), (-2, 3), (0, 7)]
    orders = [[], [], [], []]

    for p in primes:
        s = 2 * math.isqrt(p) + 2
        lo, hi = p + 1 - s, p + 1 + s
        width = hi - lo + 1
        m = math.isqrt(width) + 1
        for idx, (a0, b0) in enumerate(coeffs):
            a = a0 % p
            b = b0 % p
            disc = (4 * a * a * a + 27 * b * b) % p
            assert disc != 0
            N = certified_order(a, b, p, lo, hi, m)
            assert lo <= N <= hi
            orders[idx].append(N)

    sum_inv_ln = sum(1.0 / math.log(p) for p in primes)
    universal = 0.505166
    curves_summary = {}
    for idx, name in enumerate(names):
        vals = orders[idx]
        prime_count = sum(1 for N in vals if is_prime(N))
        anomalous = [p for p, N in zip(primes, vals) if N == p]
        supersingular = sum(1 for p, N in zip(primes, vals) if N == p + 1)
        entry = {
            "prime_order_count": prime_count,
            "koblitz_ratio": round(prime_count / sum_inv_ln, 6),
            "universal_constant": universal,
            "anomalous_count": len(anomalous),
            "anomalous_primes": anomalous,
            "supersingular_count": supersingular,
        }
        if name == "E4":
            p1 = [(p, N) for p, N in zip(primes, vals) if p % 3 == 1]
            p2 = [(p, N) for p, N in zip(primes, vals) if p % 3 == 2]
            assert all(N == p + 1 for p, N in p2)
            # For p = 1 mod 3, E4 has ordinary CM trace satisfying 4p=t^2+3v^2.
            for p, N in p1:
                t4 = p + 1 - N
                rem = 4 * p - t4 * t4
                assert rem >= 0 and rem % 3 == 0
                v4 = math.isqrt(rem // 3)
                assert v4 * v4 == rem // 3
            entry["p_mod3_1_count"] = len(p1)
            entry["p_mod3_2_count"] = len(p2)
            entry["p_mod3_1_prime_order_count"] = sum(1 for _, N in p1 if is_prime(N))
            entry["p_mod3_2_prime_order_count"] = sum(1 for _, N in p2 if is_prime(N))
            entry["p2_trace_zero_verified"] = True
            entry["p1_cm_norm_solvable"] = True
        curves_summary[name] = entry

    gl2_targets = {
        2: (2 ** 2 - 2) / ((2 - 1) ** 2 * (2 + 1)),
        3: (3 ** 2 - 2) / ((3 - 1) ** 2 * (3 + 1)),
        5: (5 ** 2 - 2) / ((5 - 1) ** 2 * (5 + 1)),
        7: (7 ** 2 - 2) / ((7 - 1) ** 2 * (7 + 1)),
    }
    pooled = orders[0] + orders[1] + orders[2]
    total_pooled = len(pooled)
    gl2_check = {}
    for l in (2, 3, 5, 7):
        k = sum(1 for N in pooled if N % l == 0)
        emp = k / total_pooled
        target = gl2_targets[l]
        se = math.sqrt(target * (1 - target) / total_pooled)
        z = (emp - target) / se
        gl2_check[str(l)] = {
            "pooled_count": k,
            "pooled_total": total_pooled,
            "empirical": round(emp, 6),
            "target": round(target, 6),
            "se": round(se, 6),
            "z": round(z, 4),
            "within_3se": abs(z) <= 3.0,
        }
    assert all(gl2_check[str(l)]["within_3se"] for l in (2, 3, 5, 7))

    result = {
        "ok": True,
        "no_sub_sqrt_claim": True,
        "primes_count": len(primes),
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "sum_inv_ln_p": round(sum_inv_ln, 6),
        "curves_summary": curves_summary,
        "gl2_check": gl2_check,
    }
    elapsed = time.monotonic() - t0
    assert elapsed < 60.0
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

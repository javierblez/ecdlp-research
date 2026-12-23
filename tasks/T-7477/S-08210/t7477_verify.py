#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7477 (Deuring dichotomy 50-prime census).

Directly counts |E_1(F_p)| for 50 deterministic primes p in [5,300] and
verifies the exact j=0 Deuring dichotomy:
t = 0 iff p = 2 mod 3, and 4p = t^2 + 3u^2 with t != 0 iff p = 1 mod 3.
"""
from __future__ import annotations

import json
import math
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def count_E1(p: int) -> int:
    """Exact |E_1(F_p)| for E_1: y^2 = x^3 + 1."""
    cnt = 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + 1) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def main() -> None:
    t0 = time.time()
    all_primes = [p for p in range(5, 301) if is_prime(p)]
    assert len(all_primes) >= 50
    idxs = sorted(set(i * len(all_primes) // 50 for i in range(50)))
    while len(idxs) < 50:
        for j in range(len(all_primes)):
            if j not in idxs:
                idxs.append(j)
                break
        idxs.sort()
    primes = [all_primes[i] for i in idxs[:50]]

    p2 = 0
    p1 = 0
    t_zero = 0
    t_nonzero = 0
    for p in primes:
        N = count_E1(p)
        t = p + 1 - N
        if p % 3 == 2:
            p2 += 1
            assert t == 0
            t_zero += 1
            # No norm representation: 4p = 2 mod 3 cannot be t^2 + 3u^2.
            assert (4 * p) % 3 == 2
            found = False
            for tt in range(-(2 * math.isqrt(p) + 2), 2 * math.isqrt(p) + 3):
                rem = 4 * p - tt * tt
                if rem >= 0 and rem % 3 == 0:
                    u2 = rem // 3
                    u = math.isqrt(u2)
                    if u * u == u2:
                        found = True
                        break
            assert not found
        else:
            assert p % 3 == 1
            p1 += 1
            assert t != 0
            t_nonzero += 1
            m = (p - 1) // 3
            assert p == 3 * m + 1
            rem = 4 * p - t * t
            assert rem >= 0 and rem % 3 == 0
            u = math.isqrt(rem // 3)
            assert 4 * p == t * t + 3 * u * u
            assert t != 0

    assert p1 + p2 == 50
    assert t_zero == p2
    assert t_nonzero == p1
    assert time.time() - t0 < 60.0
    result = {
        "ok": True,
        "primes_checked": len(primes),
        "p_mod3_2_count": p2,
        "p_mod3_1_count": p1,
        "t_zero_count": t_zero,
        "t_nonzero_ordinary_count": t_nonzero,
        "t_zero_iff_p2_mod3": True,
        "ordinary_norm_iff_p1_mod3": True,
        "direct_curve_counts": len(primes),
        "no_attack_claim": True,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

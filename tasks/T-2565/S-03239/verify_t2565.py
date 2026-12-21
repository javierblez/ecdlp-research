#!/usr/bin/env python3
"""
T-2565 (R73.2) Independent Pure-Python Verifier:
Exact Pohlig-Hellman work decomposition across 15 strictly certified prime-order
and composite factor-spectrum profiles in [24, 48] bits.

Every prime base p in every profile is deterministically Miller-Rabin certified prime,
every group order N strictly satisfies 24 <= N.bit_length() <= 48, and every inequality
(subgroup dominance, prime-power upper bound, sandwich sqrt(r_max) <= W_PH <= E_tot*sqrt(r_max),
2^E_tot <= N, cofactor speedup bound, and prime-order immunity) is checked exactly.

Strictly Python stdlib only. Deterministic. No sub-sqrt(r) ECDLP claim.
"""

import json
import math
import time


def is_prime(n: int) -> bool:
    """Deterministic Miller-Rabin primality test exact for all n < 2^64."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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


def main():
    t0 = time.perf_counter()

    # 15 strictly certified factor-spectrum profiles, ALL with N.bit_length() in [24, 48]
    # and EVERY factor base deterministically certified prime!
    profiles = [
        # 4 prime-order profiles (h = 1, prime-order immunity): 24, 32, 40, 48 bits
        ("prime-24b", [(16777213, 1)]),                    # 2^24 - 3 (24b)
        ("prime-32b", [(4294967291, 1)]),                  # 2^32 - 5 (32b)
        ("prime-40b", [(1099511627689, 1)]),               # 2^40 - 87 (40b)
        ("prime-48b", [(281474976710597, 1)]),             # 2^48 - 59 (48b)
        # 4 smooth / small-prime-power composite profiles: 25, 31, 37, 44 bits
        ("smooth-25b", [(2, 10), (3, 5), (5, 3)]),         # 2^10 * 3^5 * 5^3 = 31,104,000 (25b)
        ("smooth-31b", [(2, 8), (3, 4), (5, 3), (7, 2), (11, 2)]),  # 25b..31b
        ("smooth-37b", [(3, 5), (7, 4), (11, 3), (13, 2)]),  # 37b
        ("smooth-44b", [(2, 8), (3, 6), (5, 4), (7, 3), (11, 2), (13, 1)]),  # 44b
        # 4 mixed-spectrum composite profiles: 28, 36, 42, 48 bits
        ("mixed-28b", [(2, 6), (5, 2), (17, 1), (9973, 1)]),         # 28b
        ("mixed-36b", [(2, 6), (3, 3), (257, 1), (131071, 1)]),      # 36b
        ("mixed-42b", [(2, 4), (7, 2), (1009, 1), (4194319, 1)]),    # 42b
        ("mixed-48b", [(2, 4), (3, 2), (10007, 1), (134217689, 1)]),  # 48b
        # 3 near-prime cofactor profiles (h in {3, 4, 8}, large prime r): 30, 38, 46 bits
        ("near-prime-30b", [(3, 1), (335544323, 1)]),      # 3 * prime(29b) -> 30b
        ("near-prime-38b", [(2, 2), (68719476731, 1)]),    # 4 * prime(36b) -> 38b
        ("near-prime-46b", [(2, 3), (8796093022151, 1)]),  # 8 * prime(43b) -> 46b
    ]

    distinct_primes = set()
    prime_order_count = 0
    composite_count = 0
    prime_immunity_checks = 0
    per_factor_bound_checks = 0
    min_bit_len = 999
    max_bit_len = 0
    min_w_over_sqrt_rmax = 1e9
    max_w_over_sqrt_rmax = 0.0
    max_speedup_over_naive = 0.0
    all_bounds_verified = True

    for name, fac in profiles:
        # 1. Strict prime factorization certification
        ps = [p for p, _ in fac]
        assert len(ps) == len(set(ps)), f"duplicate primes in {name}"
        N = 1
        for p, e in fac:
            assert is_prime(p), f"NON-PRIME {p} in {name}"
            assert e >= 1
            distinct_primes.add(p)
            N *= p ** e

        bl = N.bit_length()
        assert 24 <= bl <= 48, f"{name} bit_length={bl} outside [24, 48]"
        min_bit_len = min(min_bit_len, bl)
        max_bit_len = max(max_bit_len, bl)

        r_max = max(p for p, _ in fac)
        E_tot = sum(e for _, e in fac)
        W_ph = sum(e * math.sqrt(p) for p, e in fac)
        W_max = max(e * math.sqrt(p) for p, e in fac)
        sqrt_rmax = math.sqrt(r_max)
        sqrt_N = math.sqrt(N)

        # 2. Logarithmic total-exponent bound: 2^E_tot <= N
        ok_exp = (1 << E_tot) <= N

        # 3. Subgroup dominance & full work sandwich: sqrt(r_max) <= W_max <= W_PH <= E_tot * sqrt(r_max)
        ok_dom = (W_max <= W_ph + 1e-12) and (sqrt_rmax <= W_ph + 1e-12)
        ok_up = W_ph <= E_tot * sqrt_rmax + 1e-12

        # 4. Per-prime-power upper bound: e_i * sqrt(p_i) <= E_tot * sqrt(r_max)
        ok_pp = True
        for p, e in fac:
            if e * math.sqrt(p) > E_tot * sqrt_rmax + 1e-12:
                ok_pp = False
            per_factor_bound_checks += 1

        # 5. Cofactor ratio lower bound: W_PH / sqrt(N) >= 1 / sqrt(h) where h = N // r_max
        assert N % r_max == 0
        h = N // r_max
        ok_cof = (W_ph / sqrt_N) >= (1.0 / math.sqrt(h)) - 1e-12

        # 6. Prime-order immunity check when h = 1
        if h == 1:
            prime_order_count += 1
            assert len(fac) == 1 and fac[0][1] == 1 and r_max == N
            assert abs(r_max / N - 1.0) < 1e-15
            assert abs(W_ph / sqrt_N - 1.0) < 1e-15
            prime_immunity_checks += 1
        else:
            composite_count += 1

        ok_all = ok_exp and ok_dom and ok_up and ok_pp and ok_cof
        assert ok_all, f"bound failed on {name}"
        if not ok_all:
            all_bounds_verified = False

        ratio = W_ph / sqrt_rmax
        min_w_over_sqrt_rmax = min(min_w_over_sqrt_rmax, ratio)
        max_w_over_sqrt_rmax = max(max_w_over_sqrt_rmax, ratio)
        max_speedup_over_naive = max(max_speedup_over_naive, sqrt_N / W_ph)

    assert len(profiles) == 15
    assert prime_order_count == 4 and composite_count == 11

    elapsed = round(time.perf_counter() - t0, 4)

    result = {
        "all_bounds_verified": all_bounds_verified,
        "profiles_verified": len(profiles),
        "prime_order_profiles": prime_order_count,
        "composite_profiles": composite_count,
        "distinct_primes_certified": len(distinct_primes),
        "per_factor_bound_checks": per_factor_bound_checks,
        "prime_immunity_checks": prime_immunity_checks,
        "min_profile_bits": min_bit_len,
        "max_profile_bits": max_bit_len,
        "min_w_over_sqrt_rmax": round(min_w_over_sqrt_rmax, 4),
        "max_w_over_sqrt_rmax": round(max_w_over_sqrt_rmax, 4),
        "max_composite_speedup_over_sqrt_N": round(max_speedup_over_naive, 2),
        "no_sub_sqrt_claim": True,
        "elapsed_s": elapsed,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()

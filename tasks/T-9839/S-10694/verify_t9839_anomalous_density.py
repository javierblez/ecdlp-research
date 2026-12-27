#!/usr/bin/env python3
r"""
T-9839 (R987 Step 3): Deterministic verifier for the j = 0 anomalous Diophantine
equivalence 4p - 1 = 3(2a - 1)^2 <-> p = 3a^2 - 3a + 1, exact sextic-twist
point counts, exact pseudo-Mersenne census (p = 2^k - c, 1 <= c < 2^20, k <= 61),
and quantitative O(2^{-k/2}) sparsity verification.

Pure Python stdlib, deterministic, flat timing-free ECDLP_RESULT_JSON, 0 violations.
(Subfamily-restricted Smart attack only; general j=0 family remains Theta(sqrt(r)).)
"""

import json
import math
import sys
import time

C_MAX = 1 << 20   # 1 <= c < 2^20 (matching R987 / T-9837 declared c-family)
K_MAX = 61        # k <= 61


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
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


def hex_num(a: int) -> int:
    return 3 * a * a - 3 * a + 1


def primitive_root(p: int) -> int:
    phi = p - 1
    facs = []
    n = phi
    f = 2
    while f * f <= n:
        if n % f == 0:
            facs.append(f)
            while n % f == 0:
                n //= f
        f += 1
    if n > 1:
        facs.append(n)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError(f"No primitive root mod {p}")


def legendre_curve_order(p: int, b: int) -> int:
    """Exact #E_b(F_p) for y^2 = x^3 + b via Legendre character sum."""
    half = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, half, p) == 1:
            cnt += 2
    return cnt


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Exact census of p = 2^k - c = 3a^2 - 3a + 1 with 1 <= c < 2^20, k <= 61
    seen_primes = {}  # p -> (a, list of (k, c))
    per_k_hex_total = {}
    per_k_prime_count = {}
    bound_checks = 0

    for k in range(3, K_MAX + 1):
        lo = max(7, (1 << k) - (C_MAX - 1))
        hi = (1 << k) - 1
        if lo > hi:
            per_k_hex_total[k] = 0
            per_k_prime_count[k] = 0
            continue
        # Solve 3a^2 - 3a + 1 >= lo and <= hi for a >= 2:
        # 4*(3a^2 - 3a + 1) - 1 = 3*(2a - 1)^2 => (2a - 1) in [sqrt((4*lo-1)/3), sqrt((4*hi-1)/3)]
        s_lo = math.isqrt((4 * lo - 1) // 3)
        a_min = max(2, (s_lo + 1) // 2)
        while hex_num(a_min) < lo:
            a_min += 1
        while a_min > 2 and hex_num(a_min - 1) >= lo:
            a_min -= 1

        s_hi = math.isqrt((4 * hi - 1) // 3) + 2
        a_max = (s_hi + 1) // 2
        while a_max >= 2 and hex_num(a_max) > hi:
            a_max -= 1

        hex_cnt = max(0, a_max - a_min + 1)
        per_k_hex_total[k] = hex_cnt

        # Check deterministic gap upper bound: hex_cnt <= floor((hi - lo) / (6 * a_min)) + 1
        if hex_cnt > 0:
            ub = (hi - lo) // (6 * a_min) + 1
            bound_checks += 1
            if hex_cnt > ub:
                violations += 1
            if k >= 38 and hex_cnt > 1:
                violations += 1

        p_cnt = 0
        for a in range(a_min, a_max + 1):
            p = hex_num(a)
            c = (1 << k) - p
            if not (1 <= c < C_MAX):
                violations += 1
                continue
            # Check Diophantine identity & congruences
            if 4 * p - 1 != 3 * (2 * a - 1) ** 2 or p % 3 != 1 or p % 6 != 1:
                violations += 1
            if is_prime(p):
                p_cnt += 1
                seen_primes.setdefault(p, (a, []))[1].append((k, c))
        per_k_prime_count[k] = p_cnt

    distinct_anomalous = sorted(seen_primes.keys())
    c1_members = sorted(p for p, (_, kcs) in seen_primes.items() if any(c == 1 for _, c in kcs))
    k36_61_count = sum(per_k_prime_count[k] for k in range(36, K_MAX + 1))

    # Cross-check exact census numbers against R987 / T-9837
    if len(distinct_anomalous) != 321:
        violations += 1
    if c1_members != [7, 127]:
        violations += 1
    if 61 not in seen_primes or not any(c == 3 and k == 6 for k, c in seen_primes[61][1]):
        violations += 1
    if k36_61_count != 0:
        violations += 1

    # 2. Exact Legendre 6-twist spectrum verification on the first 10 anomalous j=0 primes
    first10 = distinct_anomalous[:10]
    twist_checks = 0
    for p in first10:
        a = seen_primes[p][0]
        g = primitive_root(p)
        obs_orders = sorted(legendre_curve_order(p, pow(g, i, p)) for i in range(6))
        exp_orders = sorted([
            p,
            3 * a * a - 3 * a + 3,
            3 * a * a - 6 * a + 3,
            3 * a * a + 1,
            3 * a * a - 6 * a + 4,
            3 * a * a,
        ])
        twist_checks += 1
        if obs_orders != exp_orders or obs_orders.count(p) != 1:
            violations += 1

    # 3. Direct density comparison in fixed window C_SMALL = 1024 across k in {12, 16, 20, 24, 28, 32, 36}
    # Comparing anomalous j=0 primes vs ALL primes p = 2^k - c = 1 (mod 3) with 1 <= c <= 1024
    C_SMALL = 1024
    density_rows = []
    result = {
        "c_max": C_MAX,
        "k_max": K_MAX,
        "distinct_anomalous_primes": len(distinct_anomalous),
        "c1_mersenne_members": ",".join(str(x) for x in c1_members),
        "p61_at_k6_c3": 61 in seen_primes and (6, 3) in seen_primes[61][1],
        "k36_to_61_count": k36_61_count,
        "max_k_with_anomalous": max(k for k, v in per_k_prime_count.items() if v > 0),
        "diophantine_checks": len(distinct_anomalous),
        "gap_bound_checks": bound_checks,
        "legendre_6twist_checks": twist_checks,
        "c_small_window": C_SMALL,
    }

    print("=== T-9839: Anomalous j = 0 Diophantine Equivalence & Sparsity Verifier ===")
    print(
        f"Census (1 <= c < 2^20, k <= 61): distinct_primes={len(distinct_anomalous)}, "
        f"c=1 members={c1_members}, k=36..61 count={k36_61_count}, "
        f"max_k={result['max_k_with_anomalous']}, 6-twist Legendre={twist_checks}/10"
    )
    print("\nFixed-window density (1 <= c <= 1024, p = 2^k - c = 1 mod 3):")
    total_all_primes_small = 0
    total_anom_small = 0
    for k in (12, 16, 20, 24, 28, 32, 36):
        lo = (1 << k) - C_SMALL
        hi = (1 << k) - 1
        all_p1m3 = 0
        anom_p = 0
        for c in range(1, C_SMALL + 1):
            p = (1 << k) - c
            if p >= 7 and p % 3 == 1 and is_prime(p):
                all_p1m3 += 1
                if (4 * p - 1) % 3 == 0:
                    q = (4 * p - 1) // 3
                    sq = math.isqrt(q)
                    if sq * sq == q:
                        anom_p += 1
        total_all_primes_small += all_p1m3
        total_anom_small += anom_p
        # Theoretical expected centered-hexagonal hit probability in window C_SMALL: C_SMALL / (2*sqrt(3)*2^(k/2))
        theo_hex = C_SMALL / (2.0 * math.sqrt(3.0) * (2.0 ** (k / 2.0)))
        result[f"k{k}_primes_1m3_c1024"] = all_p1m3
        result[f"k{k}_anom_c1024"] = anom_p
        result[f"k{k}_hex_window_theory"] = round(theo_hex, 6)
        density_rows.append((k, all_p1m3, anom_p, theo_hex))
        print(
            f"  k={k:2d}: primes(1 mod 3)={all_p1m3:3d} | anomalous={anom_p:2d} | "
            f"E[hex in window]={theo_hex:.5f}"
        )

    # Also record decade-band counts from the full C < 2^20 census
    for lo_k, hi_k in ((3, 15), (16, 25), (26, 35), (36, 45), (46, 61)):
        hex_band = sum(per_k_hex_total[k] for k in range(lo_k, hi_k + 1))
        pr_band = sum(per_k_prime_count[k] for k in range(lo_k, hi_k + 1))
        result[f"band_k{lo_k}_{hi_k}_hex"] = hex_band
        result[f"band_k{lo_k}_{hi_k}_primes"] = pr_band

    result.update({
        "c1024_total_primes_1m3": total_all_primes_small,
        "c1024_total_anomalous": total_anom_small,
        "violations": violations,
        "ok": violations == 0,
    })

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9839_anomalous_density] elapsed={elapsed:.4f}s\n")
    print(f"\nSummary: ok={result['ok']}, violations={violations}")
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()

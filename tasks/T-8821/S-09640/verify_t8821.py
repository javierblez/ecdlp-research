#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8821:
Embedding-degree distribution and MOV-vulnerability rate of prime-order
j=0 curves E_b : y^2 = x^3 + b (b in {1,2,3,5,7}) over primes
p = 1 (mod 3) in [1009, 50000].

Method:
  1. Enumerate all primes p = 1 (mod 3) in [1009, 50000].
  2. Solve 4p = t^2 + 3y^2 by Cornacchia (sqrt(-3) via Tonelli-Shanks)
     and form the six sextic-twist orders
       p + 1 - tr,  tr in {t, -t, (t+3y)/2, (-t-3y)/2, (t-3y)/2, (-t+3y)/2}.
  3. For each b in {1,2,3,5,7}, find a nonzero point P on E_b and verify
     by unreduced scalar multiplication [N]P = O, [N-1]P = -P against
     each prime candidate N among the six twist orders.  Hasse's bound
     and 2N above its upper endpoint force #E_b(F_p) = N exactly.
  4. For every prime-order curve with r != p, compute the exact
     multiplicative order k = ord_r(p) by factoring r-1 (verified
     p^k = 1 mod r and p^(k/q) != 1 for every prime q | k).
     Anomalous prime-order curves with r = p (where p mod r = 0 and
     ord_r(p) is undefined) are counted and reported separately; the
     hypothesis is also checked with them conservatively included in the
     denominator.

Reports total prime-order curves, anomalous count, k-distribution over
k/(r-1), fraction with k >= (r-1)/100, MOV-vulnerable count/fraction with
k <= 24, smallest observed k, and a clear verdict.  Emits flat
timing-free scalar ECDLP_RESULT_JSON.
"""
import json
import math
import sys
import time

P_START = 1009
P_END = 50000
B_SET = (1, 2, 3, 5, 7)


def is_prime(n):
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


def tonelli_shanks(n, p):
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
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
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
    return r


def cornacchia_4p(p):
    r0 = tonelli_shanks((-3) % p, p)
    if r0 is None:
        return None
    if r0 % 2 == 0:
        r0 = p - r0
    if (r0 * r0 + 3) % p != 0:
        return None
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    if rem < 0 or rem % 3 != 0:
        return None
    y = math.isqrt(rem // 3)
    if b * b + 3 * y * y != 4 * p:
        return None
    return b, y


def six_twist_orders(p):
    ty = cornacchia_4p(p)
    if ty is None:
        return None, None
    t, y = ty
    traces = [t, -t, (t + 3 * y) // 2, (-t - 3 * y) // 2,
              (t - 3 * y) // 2, (-t + 3 * y) // 2]
    orders = [p + 1 - tr for tr in traces]
    if any(N < 1 for N in orders) or len(set(orders)) != 6:
        return None, None
    return orders, (t, y)


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, P, p):
    if k < 0:
        P = None if P is None else (P[0], (-P[1]) % p)
        k = -k
    res = None
    cur = P
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        n >>= 1
    return res


def find_nonzero_point(p, b):
    for x in range(0, 100):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    return None


def prime_factors(n):
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def multiplicative_order(p, r, factors_r_minus_1):
    k = r - 1
    for q in factors_r_minus_1:
        while k % q == 0 and pow(p % r, k // q, r) == 1:
            k //= q
    return k


def main():
    t0 = time.perf_counter()
    violations = 0

    primes = [p for p in range(P_START, P_END + 1)
              if p % 3 == 1 and is_prime(p)]
    if not primes or primes[0] != 1009:
        violations += 1

    curves = []
    cornacchia_failures = 0
    prime_candidates_total = 0
    for p in primes:
        orders, ty = six_twist_orders(p)
        if orders is None:
            cornacchia_failures += 1
            violations += 1
            continue
        t, y = ty
        if t * t + 3 * y * y != 4 * p:
            violations += 1
        cands = [N for N in orders if is_prime(N)]
        prime_candidates_total += len(cands)
        if not cands:
            continue
        root = math.isqrt(p)
        upper = p + 1 + 2 * (root + 1)
        for b in B_SET:
            P = find_nonzero_point(p, b)
            if P is None:
                violations += 1
                continue
            for N in cands:
                if ec_mul_unreduced(N, P, p) is None:
                    negP = (P[0], (-P[1]) % p)
                    if (ec_mul_unreduced(N - 1, P, p) == negP
                            and p + 1 - 2 * (root + 1) <= N <= upper
                            and 2 * N > upper):
                        curves.append((p, b, N, P))
                    else:
                        violations += 1
                    break

    total_prime_order = len(curves)
    anomalies = [(p, b, r) for p, b, r, _ in curves if r == p]
    non_anom = [(p, b, r) for p, b, r, _ in curves if r != p]
    anomalous_count = len(anomalies)

    fac_cache = {}
    k_records = []
    for p, b, r in non_anom:
        if r not in fac_cache:
            fac_cache[r] = prime_factors(r - 1)
        k = multiplicative_order(p, r, fac_cache[r])
        # Exactness checks.
        if pow(p % r, k, r) != 1:
            violations += 1
        for q in prime_factors(k):
            if pow(p % r, k // q, r) == 1:
                violations += 1
        k_records.append((p, b, r, k))

    N = len(k_records)
    ge_count = sum(1 for _, _, r, k in k_records if 100 * k >= r - 1)
    mov_records = [(p, b, r, k) for p, b, r, k in k_records if k <= 24]
    mov_count = len(mov_records)
    min_k = min(k for _, _, _, k in k_records) if k_records else 0
    ratios = sorted(k / (r - 1) for _, _, r, k in k_records)
    min_ratio = ratios[0] if ratios else 0.0
    median_ratio = ratios[len(ratios) // 2] if ratios else 0.0
    max_ratio = ratios[-1] if ratios else 0.0

    bucket_edges = (0.0, 0.01, 0.05, 0.10, 0.25, 0.50, 1.0)
    buckets = []
    for lo, hi in zip(bucket_edges, bucket_edges[1:]):
        cnt = sum(1 for x in ratios if lo <= x < hi)
        buckets.append((lo, hi, cnt))
    eq_one_count = sum(1 for x in ratios if x == 1.0)

    if N == 0:
        violations += 1

    # Hypothesis thresholds.
    frac_ge = ge_count / N if N else 0.0
    frac_mov = mov_count / N if N else 0.0
    ge_ok_exact = (100 * ge_count > 95 * N) if N else False
    mov_ok_exact = (100 * mov_count < N) if N else False
    # Conservative denominator including anomalous curves (k undefined).
    conv_N = N + anomalous_count
    ge_ok_conv = (100 * ge_count > 95 * conv_N) if conv_N else False
    mov_ok_conv = (100 * mov_count < conv_N) if conv_N else False
    hypothesis_holds = (ge_ok_exact and mov_ok_exact
                        and violations == 0)

    print(
        "| metric | value |", file=sys.stderr
    )
    print("|---|---:|", file=sys.stderr)
    print(f"| primes p=1 mod 3 in [{P_START},{P_END}] | {len(primes)} |",
          file=sys.stderr)
    print(f"| prime-order curves total | {total_prime_order} |", file=sys.stderr)
    print(f"| anomalous r=p (ord undefined) | {anomalous_count} |",
          file=sys.stderr)
    print(f"| non-anomalous prime-order curves | {N} |", file=sys.stderr)
    print(f"| k >= (r-1)/100 | {ge_count}/{N} = {frac_ge:.6f} |",
          file=sys.stderr)
    print(f"| k <= 24 (MOV-vulnerable) | {mov_count}/{N} = {frac_mov:.6f} |",
          file=sys.stderr)
    print(f"| smallest k | {min_k} |", file=sys.stderr)
    print(
        f"| k/(r-1) min / median / max | "
        f"{min_ratio:.6f} / {median_ratio:.6f} / {max_ratio:.6f} |",
        file=sys.stderr,
    )
    for lo, hi, cnt in buckets:
        print(f"| ratio in [{lo:.2f},{hi:.2f}) | {cnt} |", file=sys.stderr)
    print(f"| ratio = 1.0 | {eq_one_count} |", file=sys.stderr)
    print(f"| MOV examples (p,b,r,k) | {mov_records[:10]} |", file=sys.stderr)

    out = {
        "task": "T-8821",
        "p_min": P_START,
        "p_max": P_END,
        "primes_total": len(primes),
        "b_values": ",".join(str(b) for b in B_SET),
        "cornacchia_failures": cornacchia_failures,
        "prime_twist_candidates_total": prime_candidates_total,
        "prime_order_curves_total": total_prime_order,
        "anomalous_r_eq_p_count": anomalous_count,
        "non_anomalous_prime_order_curves": N,
        "embedding_degree_k_computed_count": N,
        "k_ge_one_percent_count": ge_count,
        "k_ge_one_percent_fraction": round(frac_ge, 6),
        "k_le_24_count": mov_count,
        "k_le_24_fraction": round(frac_mov, 6),
        "smallest_k": min_k,
        "min_ratio_k_over_r_minus_1": round(min_ratio, 6),
        "median_ratio_k_over_r_minus_1": round(median_ratio, 6),
        "max_ratio_k_over_r_minus_1": round(max_ratio, 6),
        "ratio_eq_one_count": eq_one_count,
        "k_ge_one_percent_gt_95pct_ok": ge_ok_exact,
        "mov_k_le_24_lt_1pct_ok": mov_ok_exact,
        "conservative_denominator_including_anomalies": conv_N,
        "conservative_ge_gt_95pct_ok": ge_ok_conv,
        "conservative_mov_lt_1pct_ok": mov_ok_conv,
        "mov_examples": ";".join(
            f"p={p},b={b},r={r},k={k}" for p, b, r, k in mov_records[:10]
        ),
        "no_ecdlp_security_claim": True,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": violations == 0,
    }
    for idx, (lo, hi, cnt) in enumerate(buckets):
        out[f"ratio_bucket_{idx}_lo"] = lo
        out[f"ratio_bucket_{idx}_hi"] = hi
        out[f"ratio_bucket_{idx}_count"] = cnt
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8821 verification in {elapsed:.3f}s; "
        f"prime-order={total_prime_order}, anomalous={anomalous_count}, "
        f"N={N}, ge={ge_count}/{N} ({frac_ge:.4f}), "
        f"mov={mov_count}/{N} ({frac_mov:.4f}), min_k={min_k}, "
        f"verdict={out['hypothesis_verdict']}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

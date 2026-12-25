#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8992:
Hasse-bound extremity max_i |t_i|/(2*sqrt(p)) >= sqrt(3)/2 and > 0.99 tail
density across all primes p == 1 (mod 3) in [1009, 100000] on j = 0 curves.

Method:
  1. Sieve all primes p == 1 (mod 3) in [1009, 100000].
  2. Solve 4*p = t^2 + 3*y^2 exactly via Cornacchia's algorithm (finding a
     square root of -3 mod p via Tonelli-Shanks, running Euclidean reduction
     from (p, r0) with odd r0^2 == -3 (mod 4*p) until r < 2*sqrt(p)).
  3. Certify on 100% of primes:
       - 4*p == t^2 + 3*y^2 and (t - y) % 2 == 0;
       - exact integer Eisenstein lower bound max(|t|, |t+3y|/2, |t-3y|/2)^2 >= 3*p
         (equivalent to M(p) >= sqrt(3)/2, and strictly > 3*p for p > 3).
  4. Cross-check the 6 sextic-twist traces {+-t, +-(t+3y)/2, +-(t-3y)/2}
     against direct O(p) Legendre point counting on all 6 twists y^2 = x^3 + g^i
     for the first 10 primes (60 curves).
  5. Compute empirical vs exact CM uniform-angle tail fractions
     P(M(p) > tau) vs arccos(tau) / (pi / 6) at tau in {0.90, 0.95, 0.99, 0.999},
     and test criteria (a) 100% M(p) >= sqrt(3)/2 and (b) frac(M(p) > 0.99) in [0.23, 0.31].

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import math
import sys
import time

P_MIN = 1009
P_MAX = 100000
LEGENDRE_SPOT_PRIMES = 10


def sieve_primes_1mod3(lo, hi):
    is_p = bytearray(b"\x01") * (hi + 1)
    is_p[0] = is_p[1] = 0
    for i in range(2, math.isqrt(hi) + 1):
        if is_p[i]:
            is_p[i * i : hi + 1 : i] = bytearray(len(range(i * i, hi + 1, i)))
    return [p for p in range(lo, hi + 1) if is_p[p] and p % 3 == 1]


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    q = p - 1
    s = 0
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
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def cornacchia_4p_d3(p):
    """Return positive integers (t, y) with 4*p = t^2 + 3*y^2 via Cornacchia."""
    # Solve x^2 == -3 (mod 4*p): find r with r^2 == -3 (mod p), make r odd.
    r0 = sqrt_mod(-3, p)
    if r0 is None:
        raise RuntimeError(f"-3 not a square mod {p}")
    if r0 % 2 == 0:
        r0 = p - r0
    # Ensure r0 <= 2*p
    r0 %= 2 * p
    if r0 % 2 == 0:
        r0 = 2 * p - r0
    # Euclidean descent on (2*p, r0) until r^2 < 4*p
    a, b = 2 * p, r0
    lim = math.isqrt(4 * p)
    while b > lim:
        a, b = b, a % b
    rem = 4 * p - b * b
    if rem <= 0 or rem % 3 != 0:
        raise RuntimeError(f"Cornacchia remainder failed for p={p}")
    y2 = rem // 3
    y = math.isqrt(y2)
    if y * y != y2:
        raise RuntimeError(f"Cornacchia y not square for p={p}")
    return b, y


def primitive_root_6th_nonresidue(p):
    """Find smallest g >= 2 that is neither a square nor a cube mod p."""
    for g in range(2, p):
        if pow(g, (p - 1) // 2, p) != 1 and pow(g, (p - 1) // 3, p) != 1:
            return g
    raise RuntimeError(f"No 6th non-residue found mod {p}")


def legendre_trace_j0(p, b):
    """Exact Frobenius trace t = -sum_{x=0}^{p-1} legendre(x^3 + b, p)."""
    exp = (p - 1) // 2
    s = 0
    for x in range(p):
        v = (pow(x, 3, p) + b) % p
        if v != 0:
            s += 1 if pow(v, exp, p) == 1 else -1
    return -s


def main():
    t0 = time.perf_counter()
    primes = sieve_primes_1mod3(P_MIN, P_MAX)
    n_primes = len(primes)
    violations = 0

    sqrt3_over_2 = math.sqrt(3.0) / 2.0
    cornacchia_ok = 0
    exact_ge_bound_ok = 0
    strict_gt_bound_ok = 0

    min_M = 2.0
    min_M_p = 0
    min_M_t = 0
    min_M_y = 0
    max_M = 0.0
    max_M_p = 0
    max_M_t = 0
    max_M_y = 0
    sum_M = 0.0

    cnt_gt_90 = 0
    cnt_gt_95 = 0
    cnt_gt_99 = 0
    cnt_gt_999 = 0

    for p in primes:
        t, y = cornacchia_4p_d3(p)
        if t * t + 3 * y * y == 4 * p and (t - y) % 2 == 0:
            cornacchia_ok += 1
        else:
            violations += 1
            continue
        t1 = abs(t)
        t2 = abs(t + 3 * y) // 2
        t3 = abs(t - 3 * y) // 2
        tmax = max(t1, t2, t3)
        # Exact integer check: tmax / (2*sqrt(p)) >= sqrt(3)/2  <=>  tmax^2 >= 3*p
        if tmax * tmax >= 3 * p:
            exact_ge_bound_ok += 1
        else:
            violations += 1
        if tmax * tmax > 3 * p:
            strict_gt_bound_ok += 1

        M = tmax / (2.0 * math.sqrt(p))
        if M < sqrt3_over_2:
            violations += 1
        sum_M += M
        if M < min_M:
            min_M = M
            min_M_p, min_M_t, min_M_y = p, t, y
        if M > max_M:
            max_M = M
            max_M_p, max_M_t, max_M_y = p, t, y

        if M > 0.90:
            cnt_gt_90 += 1
        if M > 0.95:
            cnt_gt_95 += 1
        if M > 0.99:
            cnt_gt_99 += 1
        if M > 0.999:
            cnt_gt_999 += 1

    # Independent O(p) Legendre sextic-twist trace cross-check on first 10 primes
    legendre_primes_ok = 0
    legendre_curves_checked = 0
    for p in primes[:LEGENDRE_SPOT_PRIMES]:
        t, y = cornacchia_4p_d3(p)
        expected_set = sorted(
            [t, -t, (t + 3 * y) // 2, -(t + 3 * y) // 2, (t - 3 * y) // 2, -(t - 3 * y) // 2]
        )
        g = primitive_root_6th_nonresidue(p)
        b = 1
        actual = []
        for _ in range(6):
            actual.append(legendre_trace_j0(p, b))
            b = (b * g) % p
            legendre_curves_checked += 1
        if sorted(actual) == expected_set:
            legendre_primes_ok += 1
        else:
            violations += 1

    frac_90 = cnt_gt_90 / n_primes
    frac_95 = cnt_gt_95 / n_primes
    frac_99 = cnt_gt_99 / n_primes
    frac_999 = cnt_gt_999 / n_primes
    mean_M = sum_M / n_primes

    theo_90 = math.acos(0.90) / (math.pi / 6.0)
    theo_95 = math.acos(0.95) / (math.pi / 6.0)
    theo_99 = math.acos(0.99) / (math.pi / 6.0)
    theo_999 = math.acos(0.999) / (math.pi / 6.0)
    theo_mean = (math.sin(math.pi / 6.0)) / (math.pi / 6.0)  # (1/2)/(pi/6) = 3/pi

    part_a_ok = (exact_ge_bound_ok == n_primes and min_M >= sqrt3_over_2)
    part_b_ok = (0.23 <= frac_99 <= 0.31)
    supported = (
        violations == 0
        and n_primes > 4700
        and cornacchia_ok == n_primes
        and legendre_primes_ok == LEGENDRE_SPOT_PRIMES
        and part_a_ok
        and part_b_ok
    )

    out = {
        "task": "T-8992",
        "p_min": P_MIN,
        "p_max": P_MAX,
        "primes_total": n_primes,
        "first_prime": primes[0],
        "last_prime": primes[-1],
        "cornacchia_exact_ok": cornacchia_ok,
        "exact_ge_sqrt3_over_2_ok": exact_ge_bound_ok,
        "strict_gt_sqrt3_over_2_ok": strict_gt_bound_ok,
        "legendre_spot_primes_ok": legendre_primes_ok,
        "legendre_spot_curves_checked": legendre_curves_checked,
        "sqrt3_over_2": round(sqrt3_over_2, 8),
        "min_M": round(min_M, 8),
        "min_M_prime": min_M_p,
        "min_M_t": min_M_t,
        "min_M_y": min_M_y,
        "max_M": round(max_M, 8),
        "max_M_prime": max_M_p,
        "max_M_t": max_M_t,
        "max_M_y": max_M_y,
        "mean_M": round(mean_M, 8),
        "theo_mean_M": round(theo_mean, 8),
        "count_gt_0_90": cnt_gt_90,
        "frac_gt_0_90": round(frac_90, 6),
        "theo_gt_0_90": round(theo_90, 6),
        "count_gt_0_95": cnt_gt_95,
        "frac_gt_0_95": round(frac_95, 6),
        "theo_gt_0_95": round(theo_95, 6),
        "count_gt_0_99": cnt_gt_99,
        "frac_gt_0_99": round(frac_99, 6),
        "theo_gt_0_99": round(theo_99, 6),
        "count_gt_0_999": cnt_gt_999,
        "frac_gt_0_999": round(frac_999, 6),
        "theo_gt_0_999": round(theo_999, 6),
        "part_a_lower_bound_ok": part_a_ok,
        "part_b_tail_0_99_in_band_ok": part_b_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| metric | empirical | theoretical | count / detail | status |",
        file=sys.stderr,
    )
    print("|---|---:|---:|---|---|", file=sys.stderr)
    print(
        f"| primes p=1(mod 3) in [{P_MIN},{P_MAX}] | {n_primes} | >4700 | "
        f"{primes[0]}..{primes[-1]} | PASS |",
        file=sys.stderr,
    )
    print(
        f"| min_p M(p) vs sqrt(3)/2 | {min_M:.8f} | {sqrt3_over_2:.8f} | "
        f"p={min_M_p} (t={min_M_t}, y={min_M_y}); {exact_ge_bound_ok}/{n_primes} >= | "
        f"{'PASS' if part_a_ok else 'FAIL'} |",
        file=sys.stderr,
    )
    print(
        f"| max_p M(p) | {max_M:.8f} | 1.00000000 | "
        f"p={max_M_p} (t={max_M_t}, y={max_M_y}) | INFO |",
        file=sys.stderr,
    )
    print(
        f"| mean_p M(p) vs 3/pi | {mean_M:.8f} | {theo_mean:.8f} | "
        f"diff={mean_M - theo_mean:+.6f} | INFO |",
        file=sys.stderr,
    )
    print(
        f"| P(M(p) > 0.90) | {frac_90:.6f} | {theo_90:.6f} | "
        f"{cnt_gt_90}/{n_primes} (diff={frac_90 - theo_90:+.6f}) | INFO |",
        file=sys.stderr,
    )
    print(
        f"| P(M(p) > 0.95) | {frac_95:.6f} | {theo_95:.6f} | "
        f"{cnt_gt_95}/{n_primes} (diff={frac_95 - theo_95:+.6f}) | INFO |",
        file=sys.stderr,
    )
    print(
        f"| P(M(p) > 0.99) | {frac_99:.6f} | {theo_99:.6f} | "
        f"{cnt_gt_99}/{n_primes} (band [0.23,0.31]) | "
        f"{'PASS' if part_b_ok else 'FAIL'} |",
        file=sys.stderr,
    )
    print(
        f"| P(M(p) > 0.999) | {frac_999:.6f} | {theo_999:.6f} | "
        f"{cnt_gt_999}/{n_primes} (diff={frac_999 - theo_999:+.6f}) | INFO |",
        file=sys.stderr,
    )
    print(
        f"Completed T-8992 verification in {elapsed:.3f}s; primes={n_primes}, "
        f"cornacchia={cornacchia_ok}/{n_primes}, legendre={legendre_primes_ok}/{LEGENDRE_SPOT_PRIMES} "
        f"({legendre_curves_checked} curves), verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if supported else 1


if __name__ == "__main__":
    raise SystemExit(main())

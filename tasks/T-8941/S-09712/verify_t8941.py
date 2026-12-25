#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8941:
Prime-order j=0 sextic-twist density across the first 500 primes
p = 1 (mod 3), p >= 1009.

For each prime p:
  - solves p = A^2 + 3 B^2 via Cornacchia (using sqrt(-3) mod p), giving
    4p = t^2 + 3 y^2 with t = 2A, y = 2B;
  - forms all 6 sextic-twist orders
      #E_b(F_p) = p + 1 - tr,
      tr in {+2A, -2A, +(A+3B), -(A+3B), +(A-3B), -(A-3B)};
  - checks the two cubic classes (b in (F_p^*)^3) have orders divisible
    by 4 and the four non-cubic classes have odd orders;
  - tests all 6 orders for primality, records prime-order twists, and
    checks the density thresholds.

Also cross-checks 20 explicit curves by direct Legendre point counting:
the first 3 primes with all 6 sextic-twist representatives b_i = g^i
(primitive root g) and 2 classes from the 4th prime; verifies exact
order multiset equality for the first 3 primes, parity/cubic-class
agreement, and direct count membership in the Cornacchia order set.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic experiment only; no ECDLP complexity or security claim.
"""
import json
import math
import sys
import time


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def prime_factors(n):
    factors = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            factors.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        factors.append(m)
    return factors


def primitive_root(p):
    fac = prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fac):
            return g
    return None


def sqrt_minus3_mod_p(p):
    """Return r with r^2 = -3 mod p using a primitive cube root of unity."""
    exp = (p - 1) // 3
    for z in range(2, p):
        omega = pow(z, exp, p)
        if omega != 1:
            r = (2 * omega + 1) % p
            if (r * r) % p == (p - 3) % p:
                return r
    return None


def cornacchia_p(p):
    """Solve p = A^2 + 3 B^2 with A,B > 0 (up to sign)."""
    r = sqrt_minus3_mod_p(p)
    if r is None:
        return None
    r = min(r, p - r)
    a, b = p, r
    lim = math.isqrt(p)
    while b > lim:
        a, b = b, a % b
    rem = p - b * b
    if rem < 0 or rem % 3 != 0:
        return None
    B = math.isqrt(rem // 3)
    if b * b + 3 * B * B != p:
        return None
    return b, B


def twist_orders(p):
    AB = cornacchia_p(p)
    if AB is None:
        return None, None
    A, B = AB
    traces = [2 * A, -2 * A, A + 3 * B, -(A + 3 * B),
              A - 3 * B, -(A - 3 * B)]
    orders = [p + 1 - tr for tr in traces]
    return (A, B), orders


def legendre_point_count(p, b):
    exp = (p - 1) // 2
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, p) == 1:
            cnt += 2
    return cnt


def is_cube_residue(b, p):
    return pow(b % p, (p - 1) // 3, p) == 1


def main():
    t0 = time.perf_counter()
    violations = 0

    primes = []
    p = 1009
    while len(primes) < 500:
        if p % 3 == 1 and is_prime(p):
            primes.append(p)
        p += 2
    if len(primes) != 500 or primes[0] != 1009:
        violations += 1

    pbar = sum(primes) / len(primes)
    inv_log_pbar = 1.0 / math.log(pbar)

    curves_total = 0
    cubic_twists_total = 0
    odd_twists_total = 0
    cubic_prime_orders = 0
    noncubic_prime_orders = 0
    total_prime_twists = 0
    primes_with_prime_twist = 0
    all_cubic_div4_ok = True
    all_noncubic_odd_ok = True
    all_two_div4_four_odd_ok = True

    for prime in primes:
        AB, orders = twist_orders(prime)
        if AB is None or orders is None or len(orders) != 6:
            violations += 1
            continue
        curves_total += 6
        cubic_orders = [o for o in orders if o % 4 == 0]
        noncubic_orders = [o for o in orders if o % 2 == 1]
        cubic_twists_total += 2
        odd_twists_total += 4
        if len(cubic_orders) != 2 or len(noncubic_orders) != 4:
            all_two_div4_four_odd_ok = False
            violations += 1
        if any(o % 4 != 0 for o in cubic_orders) or len(cubic_orders) != 2:
            all_cubic_div4_ok = False
            violations += 1
        if any(o % 2 != 1 for o in noncubic_orders) or len(noncubic_orders) != 4:
            all_noncubic_odd_ok = False
            violations += 1
        for o in cubic_orders:
            if is_prime(o):
                cubic_prime_orders += 1
                violations += 1
        cnt_prime_here = 0
        for o in noncubic_orders:
            if is_prime(o):
                noncubic_prime_orders += 1
                total_prime_twists += 1
                cnt_prime_here += 1
        if cnt_prime_here > 0:
            primes_with_prime_twist += 1

    fraction_odd_prime = (noncubic_prime_orders / odd_twists_total
                          if odd_twists_total else 0.0)
    fraction_primes_with = (primes_with_prime_twist / len(primes)
                            if primes else 0.0)
    odd_fraction_in_band_ok = 0.14 <= fraction_odd_prime <= 0.36
    exceeds_inv_log_ok = fraction_odd_prime > inv_log_pbar
    primes_fraction_ge_0p45_ok = fraction_primes_with >= 0.45
    if not odd_fraction_in_band_ok:
        violations += 1
    if not exceeds_inv_log_ok:
        violations += 1
    if not primes_fraction_ge_0p45_ok:
        violations += 1

    # Direct 20-curve cross-check (first 3 primes all 6 classes; plus
    # 2 classes from the 4th prime).
    crosscheck_specs = []
    orders_by_prime = {}
    for idx, prime in enumerate(primes[:3]):
        g = primitive_root(prime)
        AB, orders = twist_orders(prime)
        orders_by_prime[prime] = orders
        for i in range(6):
            b = pow(g, i, prime) if g is not None else None
            crosscheck_specs.append((prime, i, b, orders))
    g4 = primitive_root(primes[3])
    AB4, orders4 = twist_orders(primes[3])
    for i in (0, 1):
        b = pow(g4, i, primes[3]) if g4 is not None else None
        crosscheck_specs.append((primes[3], i, b, orders4))

    crosscheck_all_ok = True
    crosscheck_multiset_ok = True
    crosscheck_cubic_div4_ok = True
    crosscheck_noncubic_odd_ok = True
    crosscheck_cubic_classes_ok = True
    direct_counts_by_prime = {}
    for prime, idx, b, orders in crosscheck_specs:
        if b is None:
            crosscheck_all_ok = False
            violations += 1
            continue
        dcount = legendre_point_count(prime, b)
        direct_counts_by_prime.setdefault(prime, []).append(dcount)
        cube = is_cube_residue(b, prime)
        expected_cubic = idx in (0, 3)
        if cube != expected_cubic:
            crosscheck_cubic_classes_ok = False
            crosscheck_all_ok = False
            violations += 1
        if dcount not in orders:
            crosscheck_all_ok = False
            violations += 1
        if expected_cubic:
            if dcount % 4 == 0 and dcount in [o for o in orders if o % 4 == 0]:
                pass
            else:
                crosscheck_cubic_div4_ok = False
                crosscheck_all_ok = False
                violations += 1
        else:
            if dcount % 2 == 1 and dcount in [o for o in orders if o % 2 == 1]:
                pass
            else:
                crosscheck_noncubic_odd_ok = False
                crosscheck_all_ok = False
                violations += 1
    for prime, _orders in orders_by_prime.items():
        if sorted(direct_counts_by_prime.get(prime, [])) != sorted(_orders):
            crosscheck_multiset_ok = False
            crosscheck_all_ok = False
            violations += 1

    crosscheck_curves_total = len(crosscheck_specs)
    if crosscheck_curves_total != 20:
        violations += 1

    supported = (
        violations == 0
        and len(primes) == 500
        and curves_total == 3000
        and cubic_twists_total == 1000
        and odd_twists_total == 2000
        and cubic_prime_orders == 0
        and total_prime_twists == noncubic_prime_orders
        and odd_fraction_in_band_ok
        and exceeds_inv_log_ok
        and primes_fraction_ge_0p45_ok
        and all_cubic_div4_ok
        and all_noncubic_odd_ok
        and all_two_div4_four_odd_ok
        and crosscheck_curves_total == 20
        and crosscheck_all_ok
        and crosscheck_multiset_ok
        and crosscheck_cubic_div4_ok
        and crosscheck_noncubic_odd_ok
        and crosscheck_cubic_classes_ok
    )
    out = {
        "task": "T-8941",
        "primes_total": len(primes),
        "first_prime": primes[0] if primes else 0,
        "last_prime": primes[-1] if primes else 0,
        "pbar": round(pbar, 4),
        "inv_log_pbar": round(inv_log_pbar, 6),
        "curves_total": curves_total,
        "cubic_twists_total": cubic_twists_total,
        "noncubic_odd_twists_total": odd_twists_total,
        "cubic_prime_orders": cubic_prime_orders,
        "noncubic_prime_orders": noncubic_prime_orders,
        "total_prime_order_twists": total_prime_twists,
        "fraction_odd_twists_prime": round(fraction_odd_prime, 6),
        "fraction_odd_in_0p14_0p36_ok": odd_fraction_in_band_ok,
        "exceeds_inv_log_pbar_ok": exceeds_inv_log_ok,
        "primes_with_prime_twist": primes_with_prime_twist,
        "fraction_primes_with_prime_twist": round(fraction_primes_with, 6),
        "fraction_primes_with_ge_0p45_ok": primes_fraction_ge_0p45_ok,
        "primes_all_have_2div4_4odd_ok": all_two_div4_four_odd_ok,
        "all_cubic_orders_div4_ok": all_cubic_div4_ok,
        "all_noncubic_orders_odd_ok": all_noncubic_odd_ok,
        "crosscheck_curves_total": crosscheck_curves_total,
        "crosscheck_all_ok": crosscheck_all_ok,
        "crosscheck_multiset_exact_ok": crosscheck_multiset_ok,
        "crosscheck_cubic_div4_ok": crosscheck_cubic_div4_ok,
        "crosscheck_noncubic_odd_ok": crosscheck_noncubic_odd_ok,
        "crosscheck_cubic_classes_ok": crosscheck_cubic_classes_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0

    print(
        "| metric | value | threshold |",
        file=sys.stderr,
    )
    print("|---|---:|---|", file=sys.stderr)
    print(
        f"| primes p=1 mod 3 >=1009 | {len(primes)} | 500 |",
        file=sys.stderr,
    )
    print(
        f"| curves / cubic / non-cubic odd | {curves_total} / "
        f"{cubic_twists_total} / {odd_twists_total} | 3000 / 1000 / 2000 |",
        file=sys.stderr,
    )
    print(
        f"| total prime-order twists | {total_prime_twists} | - |",
        file=sys.stderr,
    )
    print(
        f"| cubic prime-order twists | {cubic_prime_orders} | 0 |",
        file=sys.stderr,
    )
    print(
        f"| fraction odd twists prime | {fraction_odd_prime:.6f} | "
        f"[0.14, 0.36] |",
        file=sys.stderr,
    )
    print(
        f"| 1 / ln(pbar) | {inv_log_pbar:.6f} | "
        f"fraction strictly above |",
        file=sys.stderr,
    )
    print(
        f"| fraction primes with >=1 prime twist | "
        f"{fraction_primes_with:.6f} | >= 0.45 |",
        file=sys.stderr,
    )
    print(
        f"| 20-curve direct cross-check | {crosscheck_all_ok} | True |",
        file=sys.stderr,
    )
    print(
        f"Completed T-8941 verification in {elapsed:.3f}s; "
        f"prime_twists={total_prime_twists}/{odd_twists_total} "
        f"({fraction_odd_prime:.4f}), primes_with={primes_with_prime_twist}/"
        f"{len(primes)} ({fraction_primes_with:.4f}), "
        f"inv_log={inv_log_pbar:.4f}, crosscheck={crosscheck_all_ok}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

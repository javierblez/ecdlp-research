#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9078:
Universal 4 | #E_{a,d}(F_p) and cyclic Z/4Z torsion on 50 complete
twisted Edwards curves a*x^2 + y^2 = 1 + d*x^2*y^2 over primes
p in [1009, 5000], with a = s^2 mod p (s != 0) and d a non-square.

For each of the first 50 primes p in [1009, 5000]:
  - selects deterministic s in [2, p-2], a=s^2 mod p, and the
    smallest non-square d mod p; certifies a square, d non-square,
    1-d*x^2 != 0 at x=0, and a != d;
  - computes exact #E_{a,d}(F_p) by summing the number of y solutions
    for every x in F_p (direct Legendre table), checking 4 | order;
  - verifies the four points {(0,1),(1/s,0),(0,-1),(-1/s,0)} form an
    exact cyclic order-4 subgroup under the unified twisted Edwards
    addition law (1/s,0) -> (0,-1) -> (-1/s,0) -> (0,1);
  - samples 600 seed-selected curve points and tests 500 random pairs
    per curve (25,000 total) for completeness:
      1 + d*x1*x2*y1*y2 != 0 (mod p) and
      1 - d*x1*x2*y1*y2 != 0 (mod p),
    also checking the unified addition output lies on the curve.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP complexity/security claim.
"""
import json
import random
import sys
import time

SEED = 9078
P_MIN = 1009
P_MAX = 5000
NUM_CURVES = 50
PAIRS_PER_CURVE = 500
POOL_SIZE = 600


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


def legendre_table(p):
    exp = (p - 1) // 2
    leg = [0] * p
    for x in range(1, p):
        leg[x] = 1 if pow(x, exp, p) == 1 else -1
    return leg


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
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
    return r if (r * r) % p == n else None


def ed_on_curve(P, a, d, p):
    x, y = P
    xx = x * x % p
    yy = y * y % p
    return (a * xx + yy - 1 - d * xx * yy) % p == 0


def ed_add(P, Q, a, d, p):
    """Unified twisted Edwards addition; returns (point, denom_ok)."""
    x1, y1 = P
    x2, y2 = Q
    t = d * x1 % p * x2 % p * y1 % p * y2 % p
    den1 = (1 + t) % p
    den2 = (1 - t) % p
    if den1 == 0 or den2 == 0:
        return None, False
    x3 = (x1 * y2 + y1 * x2) % p * pow(den1, -1, p) % p
    y3 = (y1 * y2 - a * x1 % p * x2) % p * pow(den2, -1, p) % p
    return (x3, y3), True


def count_curve_points(p, a, d, leg):
    """Exact # of affine points on a*x^2+y^2 = 1+d*x^2*y^2 over F_p."""
    total = 0
    for x in range(p):
        xx = x * x % p
        num = (1 - a * xx) % p
        den = (1 - d * xx) % p
        if den == 0:
            if num == 0:
                total += p
            continue
        rhs = num * pow(den, -1, p) % p
        if rhs == 0:
            total += 1
        elif leg[rhs] == 1:
            total += 2
    return total


def sample_points(p, a, d, leg, rng, count):
    pts = []
    seen = set()
    attempts = 0
    while len(pts) < count and attempts < count * 100:
        attempts += 1
        x = rng.randrange(p)
        xx = x * x % p
        den = (1 - d * xx) % p
        if den == 0:
            continue
        rhs = (1 - a * xx) % p * pow(den, -1, p) % p
        if rhs == 0:
            y = 0
        elif leg[rhs] == 1:
            y = sqrt_mod(rhs, p)
            if y is None:
                continue
            if rng.randrange(2):
                y = (p - y) % p
        else:
            continue
        P = (x, y)
        if P not in seen:
            seen.add(P)
            if not ed_on_curve(P, a, d, p):
                return pts, False
            pts.append(P)
    return pts, len(pts) == count


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    p = P_MIN if P_MIN % 2 == 1 else P_MIN + 1
    while p <= P_MAX and len(primes) < NUM_CURVES:
        if p % 2 == 1 and is_prime_trial(p):
            primes.append(p)
        p += 2
    if len(primes) != NUM_CURVES:
        violations += 1

    out = {
        "task": "T-9078",
        "seed": SEED,
        "p_min": P_MIN,
        "p_max": P_MAX,
        "curves_total": len(primes),
        "pairs_per_curve": PAIRS_PER_CURVE,
        "total_pairs": len(primes) * PAIRS_PER_CURVE,
        "all_square_a_ok": True,
        "all_nonsquare_d_ok": True,
        "all_divisible_by_4_ok": True,
        "all_order4_subgroup_ok": True,
        "all_25000_denominators_ok": True,
        "total_divisible_by_4": 0,
        "total_order4_subgroup_ok": 0,
        "total_pairs_ok": 0,
        "total_curves_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| # | p | s | a=s^2 | d nonsq | #E | 4|#E | Z/4 ok | "
        "pairs ok | ok |",
        file=sys.stderr)
    print(
        "|---:|---:|---:|---:|---:|---:|---|---:|---:|---|",
        file=sys.stderr)

    for idx, prime in enumerate(primes):
        leg = legendre_table(prime)
        # Deterministic varying s in [2, p-2].
        s = 2 + ((idx * 37 + 11) % (prime - 3))
        a = s * s % prime
        square_a_ok = (s % prime != 0 and (s * s - a) % prime == 0
                       and pow(a, (prime - 1) // 2, prime) == 1)
        # Smallest non-square d >= 2.
        d = 2
        while d < prime and leg[d] != -1:
            d += 1
        nonsquare_d_ok = (d < prime and d != 0
                          and pow(d, (prime - 1) // 2, prime) == prime - 1)
        a_ne_d = (a != d)
        order = count_curve_points(prime, a, d, leg)
        divisible4 = (order % 4 == 0)
        if not square_a_ok:
            out["all_square_a_ok"] = False
            violations += 1
        if not nonsquare_d_ok:
            out["all_nonsquare_d_ok"] = False
            violations += 1
        if not divisible4:
            out["all_divisible_by_4_ok"] = False
            violations += 1

        # Verify cyclic order-4 subgroup generated by (1/s,0).
        inv_s = pow(s, -1, prime)
        P1 = (inv_s, 0)
        P2 = (0, prime - 1)
        P3 = ((-inv_s) % prime, 0)
        P4 = (0, 1)
        target_set = {P1, P2, P3, P4}
        on_curve_ok = all(ed_on_curve(Q, a, d, prime)
                          for Q in target_set)
        distinct_ok = (len(target_set) == 4)
        step2, d2 = ed_add(P1, P1, a, d, prime)
        step3, d3 = ed_add(step2, P1, a, d, prime) if step2 is not None else (None, False)
        step4, d4 = ed_add(step3, P1, a, d, prime) if step3 is not None else (None, False)
        cycle_ok = (
            on_curve_ok and distinct_ok and d2 and d3 and d4
            and step2 == P2 and step3 == P3 and step4 == P4
            and P1 != P4 and P2 != P4 and P3 != P4
            and ed_add(P4, P1, a, d, prime)[0] == P1
        )
        order4_ok = (cycle_ok and a_ne_d)
        if order4_ok:
            out["total_order4_subgroup_ok"] += 1
        else:
            out["all_order4_subgroup_ok"] = False
            violations += 1

        # Completeness test on 500 random pairs per curve.
        rng = random.Random(SEED * 100000 + prime * 17 + idx)
        pool, pool_ok = sample_points(prime, a, d, leg, rng, POOL_SIZE)
        if not pool_ok:
            violations += 1
        pair_ok = 0
        for _ in range(PAIRS_PER_CURVE):
            Q1 = pool[rng.randrange(len(pool))]
            Q2 = pool[rng.randrange(len(pool))]
            x1, y1 = Q1
            x2, y2 = Q2
            t = d * x1 % prime * x2 % prime * y1 % prime * y2 % prime
            den_ok = ((1 + t) % prime != 0
                      and (1 - t) % prime != 0)
            if den_ok:
                Q3, add_ok = ed_add(Q1, Q2, a, d, prime)
                if add_ok and Q3 is not None and ed_on_curve(Q3, a, d, prime):
                    pair_ok += 1
                else:
                    violations += 1
            else:
                violations += 1
        pairs_all_ok = (pair_ok == PAIRS_PER_CURVE)
        if pairs_all_ok:
            out["total_pairs_ok"] += PAIRS_PER_CURVE
        else:
            out["all_25000_denominators_ok"] = False
            violations += 1
        if divisible4:
            out["total_divisible_by_4"] += 1

        local_ok = (square_a_ok and nonsquare_d_ok and a_ne_d
                    and divisible4 and order4_ok and pairs_all_ok)
        if local_ok:
            out["total_curves_ok"] += 1
        else:
            violations += 1

        out.update({
            f"p{idx}": prime,
            f"s{idx}": s,
            f"a{idx}": a,
            f"d{idx}": d,
            f"order{idx}": order,
            f"div4{idx}": divisible4,
            f"order4_ok{idx}": order4_ok,
            f"pairs_ok{idx}": pair_ok,
            f"ok{idx}": local_ok,
        })
        print(
            f"| {idx} | {prime} | {s} | {a} | {d} | {order} | "
            f"{divisible4} | {order4_ok} | {pair_ok}/{PAIRS_PER_CURVE} | "
            f"{local_ok} |", file=sys.stderr)

    all_ok = (
        violations == 0
        and out["all_square_a_ok"]
        and out["all_nonsquare_d_ok"]
        and out["all_divisible_by_4_ok"]
        and out["all_order4_subgroup_ok"]
        and out["all_25000_denominators_ok"]
        and out["total_divisible_by_4"] == NUM_CURVES
        and out["total_order4_subgroup_ok"] == NUM_CURVES
        and out["total_pairs_ok"] == NUM_CURVES * PAIRS_PER_CURVE
        and out["total_curves_ok"] == NUM_CURVES
    )
    out.update({
        "all_50_div4_ok": out["total_divisible_by_4"] == NUM_CURVES,
        "all_50_order4_ok": out["total_order4_subgroup_ok"] == NUM_CURVES,
        "all_25000_pairs_ok":
            out["total_pairs_ok"] == NUM_CURVES * PAIRS_PER_CURVE,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "computation_ok": violations == 0,
        "violations": violations,
        "ok": all_ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9078 in {elapsed:.3f}s; curves={NUM_CURVES}, "
        f"div4={out['total_divisible_by_4']}/50, "
        f"order4={out['total_order4_subgroup_ok']}/50, "
        f"pairs={out['total_pairs_ok']}/{NUM_CURVES*PAIRS_PER_CURVE}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

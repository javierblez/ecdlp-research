#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9145:
Supersingular j=0 cubic bijection x=(y^2-b)^((2p-1)/3) mod p and
k=2 MOV collapse for p = 2 mod 3.

For the first 50 primes p = 2 mod 3 with p >= 1013 and each
b in {1,2,3,5,7} (250 curves E_b : y^2 = x^3 + b):
  - certifies p prime, p = 2 mod 3, b nonzero, nonsingular curve;
  - verifies y -> ((y^2-b)^((2p-1)/3), y) gives p distinct affine
    points on E_b (hence a bijection F_p -> all p affine points);
  - computes exact #E_b via Legendre symbol summation and verifies
    #E_b = p + 1 (trace 0);
  - factors p+1 and verifies p^2 = 1 mod r for every odd prime factor
    r | p+1 (embedding degree k = 2).

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import sys
import time

SEED_NOTE = "deterministic"
P_MIN = 1013
N_PRIMES = 50
B_VALUES = (1, 2, 3, 5, 7)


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def prime_factors_distinct(n):
    fac = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        fac.append(m)
    return fac


def main():
    t0 = time.perf_counter()
    violations = 0
    primes = []
    p = P_MIN
    while len(primes) < N_PRIMES:
        if p % 3 == 2 and is_prime_trial(p):
            primes.append(p)
        p += 2

    out = {
        "task_id": "T-9145",
        "primes_total": len(primes),
        "b_values": ",".join(str(b) for b in B_VALUES),
        "curves_total": len(primes) * len(B_VALUES),
        "all_primes_ok": True,
        "all_b_nonzero_ok": True,
        "all_distinct_p_points_ok": True,
        "all_points_on_curve_ok": True,
        "all_orders_p_plus_1_ok": True,
        "all_k2_odd_factors_ok": True,
        "total_bij_points": 0,
        "total_order_checks": 0,
        "total_odd_factor_checks": 0,
        "first10_primes_legendre_checks": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| p | p mod 3 | b checks | map points | #E=p+1 | odd factors | "
          "k=2 ok |", file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|---|", file=sys.stderr)

    for idx, p in enumerate(primes):
        prime_ok = is_prime_trial(p) and p % 3 == 2 and p >= P_MIN
        if not prime_ok:
            out["all_primes_ok"] = False
            violations += 1
        d_exp = (2 * p - 1) // 3
        facs_odd = [r for r in prime_factors_distinct(p + 1) if r % 2 == 1]
        k2_ok = all(pow(p, 2, r) == 1 for r in facs_odd)
        if not k2_ok:
            out["all_k2_odd_factors_ok"] = False
            violations += 1
        out["total_odd_factor_checks"] += len(facs_odd)

        curve_ok_count = 0
        for b in B_VALUES:
            nonzero_ok = (b % p != 0)
            disc = (27 * b * b) % p
            if not (nonzero_ok and disc != 0):
                out["all_b_nonzero_ok"] = False
                violations += 1
            pts = set()
            on_curve = 0
            for y in range(p):
                base = (y * y - b) % p
                x = pow(base, d_exp, p)
                if (pow(x, 3, p) - (y * y - b)) % p == 0:
                    on_curve += 1
                pts.add((x, y))
            distinct_ok = (len(pts) == p and on_curve == p)
            if not distinct_ok:
                out["all_distinct_p_points_ok"] = False
                out["all_points_on_curve_ok"] = False
                violations += 1
            # Exact Legendre-symbol point count for all 250 curves
            # (includes the required first-10-prime cross-check).
            leg_sum = 0
            for x in range(p):
                leg_sum += legendre((pow(x, 3, p) + b) % p, p)
            order = p + 1 + leg_sum
            order_ok = (order == p + 1)
            out["total_order_checks"] += 1
            if idx < 10:
                out["first10_primes_legendre_checks"] += 1
            if not order_ok:
                out["all_orders_p_plus_1_ok"] = False
                violations += 1
            out["total_bij_points"] += len(pts)
            if distinct_ok and on_curve == p and order_ok:
                curve_ok_count += 1
        out.update({
            f"p{idx}": p,
            f"curves_ok{idx}": curve_ok_count,
            f"order_p_plus_1_ok{idx}": (curve_ok_count == len(B_VALUES)),
            f"odd_factors{idx}": len(facs_odd),
            f"k2_ok{idx}": k2_ok,
        })
        if curve_ok_count != len(B_VALUES):
            violations += 1
        print(f"| {p} | {p % 3} | {curve_ok_count}/{len(B_VALUES)} | "
              f"{p} | {curve_ok_count == len(B_VALUES)} | {len(facs_odd)} | "
              f"{k2_ok} |", file=sys.stderr)

    all_ok = (
        violations == 0
        and len(primes) == N_PRIMES
        and out["all_primes_ok"]
        and out["all_b_nonzero_ok"]
        and out["all_distinct_p_points_ok"]
        and out["all_points_on_curve_ok"]
        and out["all_orders_p_plus_1_ok"]
        and out["all_k2_odd_factors_ok"]
        and out["total_odd_factor_checks"] > 0
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9145 in {elapsed:.3f}s; primes={len(primes)}, "
        f"curves={len(primes)*len(B_VALUES)}, bij_points={out['total_bij_points']}, "
        f"order_checks={out['total_order_checks']}, "
        f"odd_factor_checks={out['total_odd_factor_checks']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

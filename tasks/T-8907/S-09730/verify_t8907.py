#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8907:
3-sum factor-base coverage on E : y^2 = x^3 + 7 with B = floor(p^(1/3))
over p in {1009, 2003, 3001, 4001}.

For each prime p:
  - enumerates all F_p points on E : y^2 = x^3 + 7 exactly via Legendre
    / modular square roots, obtaining #E(F_p);
  - builds F_B = {P=(x,y) in E(F_p) : 0 <= x < B}, with B = floor(p^(1/3));
  - computes all unordered 3-sums P1 + P2 + P3 with repetition allowed
    (at most C(18+2,3) = C(20,3) = 1140 triples), counting distinct
    resulting curve points including O;
  - compares empirical coverage fraction (distinct sums / #E) with the
    Poisson prediction 1 - exp(-|F_B|^3 / (6*#E)).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic experiment only; no ECDLP complexity or security claim.
"""
import itertools
import json
import math
import sys
import time

PRIMES = (1009, 2003, 3001, 4001)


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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        y = pow(n, (p + 1) // 4, p)
        return min(y, p - y)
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
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = b * b % p
        t = t * c % p
        r = r * b % p
    return min(r, p - r)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def on_curve(P, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + 7)) % p == 0


def floor_cuberoot(p):
    B = int(round(p ** (1.0 / 3.0)))
    while (B + 1) ** 3 <= p:
        B += 1
    while B ** 3 > p:
        B -= 1
    return B


def main():
    t0 = time.perf_counter()
    violations = 0
    all_in_band = True
    all_within_0p08 = True
    all_fb_size_ok = True
    all_multiset_bound_ok = True
    all_on_curve_ok = True
    results = []

    print(
        "| p | #E(F_p) | B | |F_B| | 3-sums multiset | distinct sums | "
        "empirical coverage | Poisson prediction | discrepancy | verdict |",
        file=sys.stderr,
    )
    print(
        "|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|",
        file=sys.stderr,
    )

    for p in PRIMES:
        if not is_prime(p):
            violations += 1
        pts = []
        for x in range(p):
            rhs = (pow(x, 3, p) + 7) % p
            y = sqrt_mod(rhs, p)
            if y is None:
                continue
            if y == 0:
                pts.append((x, 0))
            else:
                pts.append((x, y))
                pts.append((x, p - y))
        N = len(pts) + 1  # include O
        B = floor_cuberoot(p)
        fb = [P for P in pts if 0 <= P[0] < B]
        fb_size = len(fb)
        if fb_size > 18:
            all_fb_size_ok = False
        n_multisets = math.comb(fb_size + 2, 3)
        if n_multisets > 1140:
            all_multiset_bound_ok = False

        sums = set()
        for P1, P2, P3 in itertools.combinations_with_replacement(fb, 3):
            R = ec_add(ec_add(P1, P2, p), P3, p)
            if not on_curve(R, p):
                all_on_curve_ok = False
                violations += 1
            sums.add(R)  # includes O (None) if a triple sums to O

        coverage = len(sums) / N
        poisson = 1.0 - math.exp(-(fb_size ** 3) / (6.0 * N))
        discrepancy = coverage - poisson
        in_band = 0.05 <= coverage <= 0.35
        within = abs(discrepancy) <= 0.08
        if not in_band:
            all_in_band = False
            violations += 1
        if not within:
            all_within_0p08 = False
            violations += 1

        results.append({
            "p": p,
            "N": N,
            "B": B,
            "fb_size": fb_size,
            "n_multisets": n_multisets,
            "distinct_sums": len(sums),
            "coverage": coverage,
            "poisson": poisson,
            "discrepancy": discrepancy,
            "in_band": in_band,
            "within": within,
        })
        print(
            f"| {p} | {N} | {B} | {fb_size} | {n_multisets} | "
            f"{len(sums)} | {coverage:.6f} | {poisson:.6f} | "
            f"{discrepancy:+.6f} | {'PASS' if (in_band and within) else 'FAIL'} |",
            file=sys.stderr,
        )

    supported = (
        violations == 0
        and all_in_band
        and all_within_0p08
        and all_fb_size_ok
        and all_multiset_bound_ok
        and all_on_curve_ok
    )
    out = {
        "task": "T-8907",
        "primes_total": len(PRIMES),
        "all_coverage_in_0p05_0p35_ok": all_in_band,
        "all_discrepancy_within_0p08_ok": all_within_0p08,
        "all_fb_size_le_18_ok": all_fb_size_ok,
        "all_multisets_le_1140_ok": all_multiset_bound_ok,
        "all_sums_on_curve_ok": all_on_curve_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "ok": supported,
    }
    for idx, r in enumerate(results):
        out.update({
            f"p{idx}": r["p"],
            f"order{idx}": r["N"],
            f"B{idx}": r["B"],
            f"fb_size{idx}": r["fb_size"],
            f"multisets{idx}": r["n_multisets"],
            f"distinct_sums{idx}": r["distinct_sums"],
            f"coverage{idx}": round(r["coverage"], 6),
            f"poisson{idx}": round(r["poisson"], 6),
            f"discrepancy{idx}": round(r["discrepancy"], 6),
            f"in_band{idx}": r["in_band"],
            f"within_0p08_{idx}": r["within"],
            f"ok{idx}": r["in_band"] and r["within"],
        })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8907 verification in {elapsed:.3f}s; "
        f"all_in_band={all_in_band}, all_within_0p08={all_within_0p08}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

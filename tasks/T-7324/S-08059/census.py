#!/usr/bin/env python3
"""Pure-stdlib exhaustive divisor census for prime-index cyclotomic Cheon tori.

For prime extension index k in {2,3,5,7} and primes r in [11, 97], let
    N = Phi_k(r) = (r^k - 1)/(r - 1) = 1 + r + ... + r^(k-1).
Factor N, enumerate every positive divisor d | N, and evaluate
    W(d, N) = d + sqrt(N / d).
Record the exact divisor-set minimum, the maximizing divisor, the ratio to
sqrt(r), the ratio to the real lower bound (27*N/4)^(1/3), and the location
of the unconstrained real optimum d_star = (N/4)^(1/3).

The census certifies a divisor-set barrier for the Cheon auxiliary-input
two-stage cost model; it is not an unconditional lower bound on arbitrary
auxiliary-input ECDLP algorithms.
"""
import json
import math
import sys

PRIMES_R = [
    11, 13, 17, 19, 23, 29, 31, 37, 41, 43,
    47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
]
KS = [2, 3, 5, 7]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    # Deterministic Miller-Rabin bases for every n < 2^64.
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def pollard_rho(n: int, seed: int) -> int:
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    c = (seed % (n - 1)) + 1
    x = (seed * seed + 3) % n
    y = x
    g = 1
    while g == 1:
        x = (x * x + c) % n
        y = (y * y + c) % n
        y = (y * y + c) % n
        g = math.gcd(abs(x - y), n)
    return g


def factor_map(n: int, seed: int = 1) -> dict:
    """Return {prime: exponent} for n using deterministic Miller-Rabin + rho."""
    factors = {}
    stack = [(n, seed)]
    while stack:
        m, sd = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            factors[m] = factors.get(m, 0) + 1
            continue
        # Strip tiny factors first for speed and to keep rho inputs composite.
        small = 2
        stripped = False
        while small <= 47 and small * small <= m:
            while m % small == 0:
                factors[small] = factors.get(small, 0) + 1
                m //= small
                stripped = True
            small += 1
        if stripped:
            if m > 1:
                stack.append((m, sd + 1))
            continue
        g = pollard_rho(m, sd)
        if g == m:
            g = pollard_rho(m, sd + 17)
        stack.append((g, sd + 3))
        stack.append((m // g, sd + 7))
    return factors


def all_divisors(factors: dict) -> list:
    divs = [1]
    for p, e in sorted(factors.items()):
        powers = [1]
        for _ in range(e):
            powers.append(powers[-1] * p)
        divs = [d * q for d in divs for q in powers]
    return sorted(divs)


def cyclotomic_poly(k: int, r: int) -> int:
    total = 0
    p = 1
    for _ in range(k):
        total += p
        p *= r
    return total


def run_census():
    cells = []
    for k in KS:
        for r in PRIMES_R:
            N = cyclotomic_poly(k, r)
            fac = factor_map(N, seed=1000 * k + r)
            # Verify factorization exactly.
            prod = 1
            for p, e in fac.items():
                prod *= p ** e
            if prod != N:
                raise RuntimeError(f"factorization mismatch for k={k} r={r}")
            for p in fac:
                if not is_prime(p):
                    raise RuntimeError(f"nonprime factor {p} for k={k} r={r}")
            divs = all_divisors(fac)
            for d in divs:
                if N % d != 0:
                    raise RuntimeError(f"non-divisor {d} for N={N}")
            best_d = None
            best_w = None
            for d in divs:
                w = d + math.sqrt(N / d)
                if best_w is None or w < best_w:
                    best_w = w
                    best_d = d
            lower = (27.0 * N / 4.0) ** (1.0 / 3.0)
            d_star = (N / 4.0) ** (1.0 / 3.0)
            bound_ok = best_w >= lower - 1e-9
            cube_bound_ok = 4.0 * (best_w ** 3) >= 27.0 * N - 1e-6
            cells.append({
                "k": k,
                "r": r,
                "N": N,
                "factorization": {str(p): e for p, e in sorted(fac.items())},
                "tau": len(divs),
                "divisors": divs,
                "d_opt": best_d,
                "W_min": best_w,
                "W_min_over_sqrt_r": best_w / math.sqrt(r),
                "W_min_over_N_cuberoot": best_w / (N ** (1.0 / 3.0)),
                "N_cuberoot_over_d_opt": (N ** (1.0 / 3.0)) / best_d,
                "d_star_real": d_star,
                "d_star_is_divisor": any(abs(d - d_star) < 1e-12 for d in divs),
                "d_star_is_integer": abs(d_star - round(d_star)) < 1e-12,
                "lower_bound": lower,
                "bound_ok": bound_ok,
                "cube_bound_ok": cube_bound_ok,
                "gap_over_lower": best_w / lower,
            })
    return cells


def main():
    cells = run_census()
    # Per-cell table (human-readable, deterministic).
    print("k  r   N               tau d_opt  W_min      W/sqrt(r)  W/N^(1/3)  lb         d_star  d*div")
    for c in cells:
        print(
            f"{c['k']}  {c['r']:>2}  {c['N']:<15} {c['tau']:>3} "
            f"{c['d_opt']:<6} {c['W_min']:<10.4f} "
            f"{c['W_min_over_sqrt_r']:<10.6f} {c['W_min_over_N_cuberoot']:<10.6f} "
            f"{c['lower_bound']:<10.4f} {c['d_star_real']:<7.3f} "
            f"{str(c['d_star_is_divisor']):<5}"
        )

    by_k = {}
    for c in cells:
        by_k.setdefault(c["k"], []).append(c)

    all_bound_ok = all(c["bound_ok"] and c["cube_bound_ok"] for c in cells)
    # Split each k-grid into early (first 10 primes, r <= 43) and late
    # (last 10 primes, r >= 53) halves to test robust growth despite divisor jumps.
    early = {k: by_k[k][:10] for k in KS}
    late = {k: by_k[k][-10:] for k in KS}
    k2 = by_k[2]
    k2_strictly_decreasing = all(
        k2[i + 1]["W_min_over_sqrt_r"] < k2[i]["W_min_over_sqrt_r"]
        for i in range(len(k2) - 1)
    )
    k2_decreasing_overall = k2[-1]["W_min_over_sqrt_r"] < k2[0]["W_min_over_sqrt_r"]
    k2_below_one = min(c["W_min_over_sqrt_r"] for c in k2) < 1.0
    k2_late_all_below_one = all(c["W_min_over_sqrt_r"] < 1.0 for c in late[2])
    k2_early_all_above_one = all(c["W_min_over_sqrt_r"] > 1.0 for c in early[2])
    # k>=3 ratios all exceed 1; the divisor-set minimum can jump at prime N,
    # so growth is measured on halves and endpoints, not cell-to-cell strictly.
    k3plus_all_gt_one = all(
        c["W_min_over_sqrt_r"] > 1.0
        for k in (3, 5, 7) for c in by_k[k]
    )
    k3plus_monotone_pointwise = all(
        all(
            by_k[k][i + 1]["W_min_over_sqrt_r"] > by_k[k][i]["W_min_over_sqrt_r"]
            for i in range(len(by_k[k]) - 1)
        )
        for k in (3, 5, 7)
    )
    k3plus_halves_grow = all(
        min(c["W_min_over_sqrt_r"] for c in late[k]) >
        min(c["W_min_over_sqrt_r"] for c in early[k])
        for k in (3, 5, 7)
    )
    k3plus_endpoints_grow = all(
        by_k[k][-1]["W_min_over_sqrt_r"] > by_k[k][0]["W_min_over_sqrt_r"]
        for k in (3, 5, 7)
    )
    k3plus_min_by_k = [min(c["W_min_over_sqrt_r"] for c in by_k[k]) for k in (3, 5, 7)]
    # Real optimum is usually not an integer divisor; record counts.
    non_divisor_count = sum(1 for c in cells if not c["d_star_is_divisor"])
    non_integer_count = sum(1 for c in cells if not c["d_star_is_integer"])
    fractional_divisor_optima = sum(
        1 for c in cells
        if c["d_star_is_divisor"] and not c["d_star_is_integer"]
    )
    summary = {
        "ok": True,
        "cells": len(cells),
        "primes_per_k": len(PRIMES_R),
        "ks": KS,
        "all_bound_respected": all_bound_ok,
        "k2_strictly_decreasing": k2_strictly_decreasing,
        "k2_decreasing_overall": k2_decreasing_overall,
        "k2_below_one": k2_below_one,
        "k2_early_all_above_one": k2_early_all_above_one,
        "k2_late_all_below_one": k2_late_all_below_one,
        "k3plus_all_ratio_gt_one": k3plus_all_gt_one,
        "k3plus_monotone_pointwise": k3plus_monotone_pointwise,
        "k3plus_halves_grow": k3plus_halves_grow,
        "k3plus_endpoints_grow": k3plus_endpoints_grow,
        "k3plus_min_by_k": k3plus_min_by_k,
        "k3plus_min_ratio": min(k3plus_min_by_k),
        "k2_min_ratio": round(min(c["W_min_over_sqrt_r"] for c in k2), 6),
        "k2_max_ratio": round(max(c["W_min_over_sqrt_r"] for c in k2), 6),
        "k2_first_ratio": round(k2[0]["W_min_over_sqrt_r"], 6),
        "k2_last_ratio": round(k2[-1]["W_min_over_sqrt_r"], 6),
        "non_divisor_optima": non_divisor_count,
        "non_integer_optima": non_integer_count,
        "fractional_divisor_optima": fractional_divisor_optima,
    }
    print(json.dumps(summary, sort_keys=True))
    return summary


if __name__ == "__main__":
    main()

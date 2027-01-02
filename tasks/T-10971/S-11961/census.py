#!/usr/bin/env python3
"""
T-10971: Residual smoothness bias driven by small odd prime (3-torsion) divisibility.

Replicate the Maurer-Wolf smoothness census on random short Weierstrass curves
over 16-bit prime fields. Stratify curves by v3(#E) (3-adic valuation of the
group order) and by presence of a rational 3-torsion point, then compare the
smooth fraction of #E against 3-adic-matched uniform Hasse-interval controls
within each stratum.

Smooth indicator (u = 2, matching Dickman rho(2) baseline): q = largest prime
factor of N; N is "smooth" iff q^2 <= N.

Hypothesis: the residual ~+0.06 smoothness excess persisting in all 2-torsion
strata (incl. R = 0) is driven by small odd-prime (especially 3) divisibility of
#E, not by 2-torsion. If stratifying by v3(#E) removes the residual excess
(excess near zero within each v3 stratum), the hypothesis is supported.

Run: python3 census.py
Prints ECDLP_RESULT_JSON: {...} on the final line.
"""

import random
import sys
import json
import math
from collections import defaultdict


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def point_count(p, a, b):
    """#E(F_p) = p + 1 + sum_x legendre(x^3 + a x + b, p)."""
    total = 0
    for x in range(p):
        val = (x * x * x + a * x + b) % p
        total += legendre(val, p)
    return p + 1 + total


def v3(n):
    k = 0
    while n % 3 == 0:
        n //= 3
        k += 1
    return k


def largest_prime_factor(n):
    max_pf = 1
    m = n
    d = 2
    while d * d <= m:
        while m % d == 0:
            max_pf = d
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        max_pf = m
    return max_pf


def is_smooth_u2(n):
    """Smooth iff largest prime factor q satisfies q^2 <= n (u = 2)."""
    if n <= 1:
        return True
    q = largest_prime_factor(n)
    return q * q <= n


def has_rational_3_torsion(p, a, b):
    """Rational 3-torsion point P (3P = O, P != O) exists iff the 3-division
    polynomial psi3(x) = 3x^4 + 6 a x^2 + 12 b x - a^2 has a root x in F_p for
    which y^2 = x^3 + a x + b is a nonzero square (y exists, y != 0)."""
    for x in range(p):
        psi3 = (3 * pow(x, 4, p) + 6 * a * x * x + 12 * b * x - a * a) % p
        if psi3 == 0:
            rhs = (x * x * x + a * x + b) % p
            if rhs != 0 and legendre(rhs, p) == 1:
                return True
    return False


def haasse_interval(p):
    s = math.isqrt(p)
    return p + 1 - 2 * s, p + 1 + 2 * s


def main():
    random.seed(20260102)
    # 16-bit primes in [30000, 65535]
    primes = [n for n in range(30000, 65536) if is_prime(n)]
    random.shuffle(primes)
    n_primes = 25
    curves_per_prime = 14
    primes = primes[:n_primes]
    total_curves = n_primes * curves_per_prime

    print(f"primes: {n_primes} (16-bit), curves/prime: {curves_per_prime}, total curves: {total_curves}")

    strata = defaultdict(list)      # (v3, has_3torsion) -> list of smooth bools (EC)
    controls = defaultdict(list)    # v3 -> list of smooth bools (Hasse-interval controls)
    curve_details = []

    for p in primes:
        lo, hi = haasse_interval(p)
        for _ in range(curves_per_prime):
            while True:
                a = random.randrange(p)
                b = random.randrange(p)
                if (4 * a * a * a + 27 * b * b) % p != 0:
                    break
            N = point_count(p, a, b)
            k = v3(N)
            tors3 = has_rational_3_torsion(p, a, b)
            smooth = is_smooth_u2(N)
            strata[(k, tors3)].append(smooth)
            curve_details.append({"p": p, "a": a, "b": b, "#E": N, "v3": k,
                                  "3torsion": tors3, "smooth": smooth})
            # 3-adic-matched control: uniform integer in Hasse interval with same v3 = k
            for _attempt in range(5000):
                c = random.randint(lo, hi)
                if c > 0 and v3(c) == k:
                    controls[k].append(is_smooth_u2(c))
                    break

    print(f"\n{'v3':>4} {'3tors':>6} {'n':>6} {'ec_frac':>10} {'ctrl_n':>7} {'ctrl_frac':>10} {'excess':>9}")
    print("-" * 70)
    results = {}
    for k in sorted({k for (k, _) in strata} | set(controls.keys())):
        for tors3 in (False, True):
            key = (k, tors3)
            vals = strata.get(key)
            if not vals:
                continue
            n = len(vals)
            sf = sum(vals) / n
            ctrl = controls.get(k, [])
            cn = len(ctrl)
            cf = sum(ctrl) / cn if cn else float("nan")
            excess = sf - cf
            results[f"v3={k}_3tors={tors3}"] = {
                "v3": k,
                "rational_3_torsion": tors3,
                "n": n,
                "ec_smooth_frac": sf,
                "control_n": cn,
                "control_smooth_frac": cf,
                "excess": excess,
            }
            print(f"{k:>4} {str(tors3):>6} {n:>6} {sf:>10.4f} {cn:>7} {cf:>10.4f} {excess:>+9.4f}")

    # Pooled residual excess (stratum-weighted)
    ec_smooth = sum(r["ec_smooth_frac"] * r["n"] for r in results.values())
    ec_n = sum(r["n"] for r in results.values())
    ctrl_smooth = sum(r["control_smooth_frac"] * r["control_n"] for r in results.values())
    ctrl_n = sum(r["control_n"] for r in results.values())
    pooled_ec = ec_smooth / ec_n if ec_n else float("nan")
    pooled_ctrl = ctrl_smooth / ctrl_n if ctrl_n else float("nan")
    pooled_excess = pooled_ec - pooled_ctrl

    # Residual excess after stratification: mean of per-stratum excesses (unweighted)
    per_stratum_excesses = [r["excess"] for r in results.values()]
    mean_stratum_excess = sum(per_stratum_excesses) / len(per_stratum_excesses) if per_stratum_excesses else float("nan")
    max_abs_excess = max(abs(e) for e in per_stratum_excesses) if per_stratum_excesses else float("nan")

    print(f"\nPooled EC smooth fraction:        {pooled_ec:.4f} ({ec_n} curves)")
    print(f"Pooled control smooth fraction:   {pooled_ctrl:.4f} ({ctrl_n} controls)")
    print(f"Pooled excess:                    {pooled_excess:+.4f}")
    print(f"Mean per-stratum excess:          {mean_stratum_excess:+.4f}")
    print(f"Max |per-stratum excess|:         {max_abs_excess:.4f}")

    # Decision: residual excess near zero within each v3 stratum supports hypothesis
    near_zero = max_abs_excess < 0.02
    supported = near_zero
    print(f"\nMax |per-stratum excess| < 0.02: {near_zero}")
    print(f"Hypothesis SUPPORTED: {supported}")

    outcome = "supports" if supported else "inconclusive"
    result_json = {
        "task": "T-10971",
        "ok": True,
        "hypothesis": "residual smoothness bias driven by small odd prime (3-torsion) divisibility of #E",
        "smooth_definition": "largest prime factor q with q^2 <= N (u=2, Dickman rho(2))",
        "primes": n_primes,
        "curves_per_prime": curves_per_prime,
        "total_curves": total_curves,
        "pooled_ec_smooth_frac": pooled_ec,
        "pooled_control_smooth_frac": pooled_ctrl,
        "pooled_excess": pooled_excess,
        "mean_per_stratum_excess": mean_stratum_excess,
        "max_abs_per_stratum_excess": max_abs_excess,
        "max_abs_excess_below_0_02": near_zero,
        "hypothesis_supported": supported,
        "results": results,
        "outcome": outcome,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result_json))

    with open("results.json", "w") as f:
        json.dump(result_json, f, indent=2)
    print("Saved results.json")


if __name__ == "__main__":
    main()

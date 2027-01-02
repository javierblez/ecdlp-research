#!/usr/bin/env python3
"""Deterministic verifier for T-11092 (ECDLP.R1133.H2).

Checks the exact integer identity
  4*(u^2+u*v*t+v^2*p) = (2*u+v*t)^2 + v^2*(4*p-t^2)
and lower bounds >= 4p-t^2 >= D_min for v != 0, Hasse t^2<=4p, D_min>=0,
over small grid and deterministic larger samples.
"""
import json
import math
import random


def check(p, t, u, v, Dmin):
    if not (t * t <= 4 * p and 0 <= Dmin <= 4 * p - t * t and v != 0):
        return True
    deg = u * u + u * v * t + v * v * p
    lhs = 4 * deg
    rhs = (2 * u + v * t) ** 2 + v * v * (4 * p - t * t)
    return lhs == rhs and lhs >= 4 * p - t * t and lhs >= Dmin


def main():
    cases = ok = 0
    for p in range(1, 21):
        tmax = math.isqrt(4 * p)
        for t in range(-tmax, tmax + 1):
            if t * t > 4 * p:
                continue
            Dmax = 4 * p - t * t
            for u in range(-4, 5):
                for v in (-3, -2, -1, 1, 2, 3):
                    for Dmin in (0, Dmax // 2, Dmax):
                        cases += 1
                        if check(p, t, u, v, Dmin):
                            ok += 1
    rng = random.Random(113302)
    big = bigok = 0
    for _ in range(5000):
        p = rng.randint(1, 10**9)
        tmax = math.isqrt(4 * p)
        t = rng.randint(-tmax, tmax)
        Dmax = 4 * p - t * t
        Dmin = rng.randint(0, Dmax)
        u = rng.randint(-10**5, 10**5)
        v = rng.choice([-1, 1]) * rng.randint(1, 10**5)
        big += 1
        if check(p, t, u, v, Dmin):
            bigok += 1
    summary = {
        "ok": cases == ok and big == bigok,
        "grid_cases_checked": cases,
        "grid_cases_passed": ok,
        "large_samples_checked": big,
        "large_samples_passed": bigok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

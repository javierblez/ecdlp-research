#!/usr/bin/env python3
"""T-10598: Maurer-Wolf smoothness census threshold for small primes.

For each prime r in {47, 17, 5, 101, 257}:
  * draw 50 deterministic random curves y^2 = x^3 + a*x + b over F_r
    (random.Random(r*1000+seed); redraw if discriminant 4a^3+27b^2 == 0 mod r)
  * compute #E(F_r) = r + 1 + sum_x legendre(x^3 + a*x + b, r)
  * take the largest prime factor q of #E(F_r)
  * count seeds with q^2 < r (i.e. q < sqrt(r))

Pure Python stdlib. Deterministic: same seeds and RNG every run.
"""
import json
import math
import random


PRIMES = [47, 17, 5, 101, 257]
N_SEEDS = 50


def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    return 1 if pow(v, (p - 1) // 2, p) == 1 else -1


def curve_order(a, b, p):
    """#E(F_p) for y^2 = x^3 + a*x + b via Legendre-symbol sum."""
    return p + 1 + sum(legendre((x * x * x + a * x + b) % p, p) for x in range(p))


def largest_prime_factor(n):
    """Return the largest prime factor of n (n >= 2)."""
    q = 1
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            q = d
            m //= d
        d += 1 if d == 2 else 2  # 2, then odd numbers
    if m > 1:
        q = m
    return q


def draw_curve(rng, p):
    """Draw random (a,b) in F_p^2, redrawing on discriminant zero."""
    while True:
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0:
            return a, b


def census_for_prime(r):
    q_values = []
    smooth_count = 0
    seeds = []
    for seed in range(N_SEEDS):
        rng = random.Random(r * 1000 + seed)
        a, b = draw_curve(rng, r)
        n = curve_order(a, b, r)
        q = largest_prime_factor(n)
        q_values.append(q)
        is_smooth = q * q < r
        if is_smooth:
            smooth_count += 1
        seeds.append({
            "seed": seed,
            "a": a,
            "b": b,
            "order": n,
            "q": q,
            "q2_lt_r": is_smooth,
        })
    return {
        "r": r,
        "sqrt_r": math.sqrt(r),
        "q_values": q_values,
        "smooth_count": smooth_count,
        "smooth_fraction": smooth_count / N_SEEDS,
        "seeds": seeds,
    }


def main():
    results = []
    for r in PRIMES:
        results.append(census_for_prime(r))
    out = {
        "task": "T-10598",
        "primes": PRIMES,
        "n_seeds": N_SEEDS,
        "criterion": "q*q < r (largest prime factor q of #E_aux(F_r))",
        "results": results,
    }
    # Compact summary (printed before the machine-readable JSON block)
    for res in results:
        print(f"r={res['r']}: smooth (q^2<r): {res['smooth_count']}/{N_SEEDS} "
              f"= {res['smooth_fraction']:.3f}")
    # Machine-readable result: printed LAST (compact, single line) so the final
    # stdout line is valid JSON. The pretty-printed copy goes to census_data.json.
    print(json.dumps(out))
    with open("census_data.json", "w") as fh:
        json.dump(out, fh, indent=2)
    return out


if __name__ == "__main__":
    main()

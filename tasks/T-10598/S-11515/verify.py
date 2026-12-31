#!/usr/bin/env python3
"""Independent verification of T-10598 census_data.json.

Recomputes the census from scratch (deterministic seeds random.Random(r*1000+seed),
redraw on discriminant zero, #E via Legendre symbol sum, largest prime factor q)
and asserts every field matches census_data.json. Prints a clean summary table.
"""
import json
import math
import random
import sys


PRIMES = [47, 17, 5, 101, 257]
N_SEEDS = 50


def legendre(v, p):
    v %= p
    if v == 0:
        return 0
    return 1 if pow(v, (p - 1) // 2, p) == 1 else -1


def curve_order(a, b, p):
    return p + 1 + sum(legendre((x * x * x + a * x + b) % p, p) for x in range(p))


def largest_prime_factor(n):
    q = 1
    m = n
    d = 2
    while d * d <= m:
        while m % d == 0:
            q = d
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        q = m
    return q


def draw_curve(rng, p):
    while True:
        a = rng.randrange(p)
        b = rng.randrange(p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0:
            return a, b


def recompute(r):
    rows = []
    for seed in range(N_SEEDS):
        rng = random.Random(r * 1000 + seed)
        a, b = draw_curve(rng, r)
        n = curve_order(a, b, r)
        q = largest_prime_factor(n)
        rows.append({
            "seed": seed, "a": a, "b": b, "order": n,
            "q": q, "q2_lt_r": q * q < r,
        })
    q_values = [row["q"] for row in rows]
    smooth = sum(1 for row in rows if row["q2_lt_r"])
    return {
        "r": r, "sqrt_r": math.sqrt(r), "q_values": q_values,
        "smooth_count": smooth, "smooth_fraction": smooth / N_SEEDS, "seeds": rows,
    }


def main():
    with open("census_data.json") as fh:
        stored = json.load(fh)

    assert stored["task"] == "T-10598", stored["task"]
    assert stored["primes"] == PRIMES, stored["primes"]
    assert stored["n_seeds"] == N_SEEDS
    assert len(stored["results"]) == len(PRIMES)

    errors = 0
    print("Prime | sqrt(r) | smooth q^2<r | fraction | sample q values")
    print("----- | ------- | ------------ | -------- | ---------------")
    for idx, r in enumerate(PRIMES):
        expected = recompute(r)
        got = stored["results"][idx]
        assert got["r"] == r, (idx, got["r"], r)
        assert got["q_values"] == expected["q_values"], (r, "q_values")
        assert got["smooth_count"] == expected["smooth_count"], (r, "count")
        assert got["seeds"] == expected["seeds"], (r, "seeds")
        # sanity: every curve non-singular, order in Hasse interval
        for row in got["seeds"]:
            disc = (4 * pow(row["a"], 3, r) + 27 * pow(row["b"], 2, r)) % r
            assert disc != 0, (r, row["seed"], "singular")
            lo = r + 1 - 2 * math.sqrt(r)
            hi = r + 1 + 2 * math.sqrt(r)
            assert lo <= row["order"] <= hi, (r, row["seed"], row["order"])
            # q really is the largest prime factor of order
            assert largest_prime_factor(row["order"]) == row["q"], (r, row["seed"])
        print(f"{r:5d} | {math.sqrt(r):7.3f} | {expected['smooth_count']:>4d}/{N_SEEDS}"
              f" | {expected['smooth_fraction']:.3f} | {expected['q_values'][:8]} ...")
    print()
    print("ALL CHECKS PASSED: census_data.json matches independent recomputation.")
    return 0


if __name__ == "__main__":
    sys.exit(main())

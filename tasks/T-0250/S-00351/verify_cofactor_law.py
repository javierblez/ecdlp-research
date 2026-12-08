"""Exhaustive exact checks for cofactor multiplication on C_m x C_n."""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import gcd, isqrt, lcm


ZERO = (0, 0)


def prime_divisors(n):
    return [
        r for r in range(2, n + 1)
        if n % r == 0 and all(r % t for t in range(2, isqrt(r) + 1))
    ]


def times(k, point, m, n):
    x, y = point
    return k * x % m, k * y % n


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def check_case(m, n, r):
    # r divides n since m divides n. Each input of the uniform law has weight 1.
    size = m * n
    h = size // r
    group = list(product(range(m), range(n)))
    fibers = defaultdict(list)
    torsion = set()
    for x in group:
        fibers[times(h, x, m, n)].append(x)
        if times(r, x, m, n) == ZERO:
            torsion.add(x)

    gm, gn = gcd(h, m), gcd(h, n)
    expected_kernel = set(product(range(0, m, m // gm), range(0, n, n // gn)))
    expected_image = set(product(range(0, m, gm), range(0, n, gn)))
    key = f"C{m}xC{n}, r={r}"
    check(set(fibers[ZERO]) == expected_kernel, f"{key}: kernel elements")
    check(set(fibers) == expected_image, f"{key}: image elements")
    check(all(len(preimages) == gm * gn for preimages in fibers.values()), f"{key}: fibers")
    check(len(fibers) * gm * gn == size and set(fibers) <= torsion, f"{key}: image")

    rank = 1 + int(m % r == 0)
    check(len(torsion) == r ** rank, f"{key}: r-torsion rank")
    check(len(fibers) == (r if rank == 1 else 1), f"{key}: cofactor image rank")
    if rank == 1:
        check(set(fibers) == torsion, f"{key}: unique subgroup")

    # Every nonzero r-torsion element has order r. Enumerate each line once,
    # and explicitly check its generator and all scalar multiples.
    covered = set()
    profiles = []
    for gen in sorted(torsion - {ZERO}):
        if gen in covered:
            continue
        x, y = gen
        check(lcm(m // gcd(m, x), n // gcd(n, y)) == r, f"{key}: generator order")
        scalar_outputs = [times(k, gen, m, n) for k in range(1, r)]
        target = set(scalar_outputs)
        check(ZERO not in target and len(target) == r - 1, f"{key}: nonzero target")
        check(covered.isdisjoint(target) and target <= torsion, f"{key}: subgroup partition")
        covered.update(target)

        # Two different experiments: test the raw point, or multiply by h
        # first and then test that the output is a nonzero member of this H.
        raw_counts = Counter(a for a in group if a in target)
        cleared_counts = {
            a: len(preimages) for a, preimages in fibers.items() if a in target
        }
        raw_hits = sum(raw_counts.values())
        cleared_hits = sum(cleared_counts.values())
        raw_probability = Fraction(raw_hits, size)
        cleared_probability = Fraction(cleared_hits, size)
        check(raw_probability == Fraction(r - 1, size), f"{key}: raw acceptance")
        check(all(raw_counts[a] == 1 for a in target), f"{key}: raw uniformity")
        check(cleared_hits == gm * gn * len(target & expected_image), f"{key}: cleared mass")
        expected_probability = Fraction(r - 1, r) if rank == 1 else Fraction(0)
        check(cleared_probability == expected_probability, f"{key}: cleared acceptance")

        conditional = None
        if cleared_hits:
            conditional = Fraction(1, r - 1)
            check(set(cleared_counts) == target, f"{key}: conditional support")
            check(all(Fraction(c, cleared_hits) == conditional for c in cleared_counts.values()),
                  f"{key}: conditional uniformity")
        profiles.append({
            "generator": gen,
            "raw_acceptance": str(raw_probability),
            "cofactor_acceptance": str(cleared_probability),
            "cofactor_conditional_per_nonzero_target": None if conditional is None else str(conditional),
        })

    check(covered == torsion - {ZERO}, f"{key}: complete subgroup partition")
    check(len(profiles) == (1 if rank == 1 else r + 1), f"{key}: number of subgroups")
    return {
        "m": m, "n": n, "r": r, "h": h, "h_mod_r": h % r, "torsion_rank": rank,
        "kernel_size": gm * gn, "image_size": len(fibers), "order_r_subgroups": len(profiles),
        "raw_acceptance_any_order_r": str(Fraction(len(torsion) - 1, size)),
        "targets": profiles,
    }


def main():
    cases = points = subgroups = rank_one = rank_two = 0
    examples = []
    showcase = {(1, 9, 3), (3, 9, 3), (2, 18, 3), (5, 5, 5)}
    for m in range(1, 17):
        for n in range(m, 49, m):
            for r in prime_divisors(n):
                result = check_case(m, n, r)
                cases += 1
                points += m * n
                subgroups += result["order_r_subgroups"]
                rank_one += result["torsion_rank"] == 1
                rank_two += result["torsion_rank"] == 2
                if (m, n, r) in showcase:
                    examples.append(result)
    check(cases == 281 and points == 38851, "exhaustive range")
    print(json.dumps({
        "ok": True, "group_prime_cases": cases, "input_points": points,
        "target_subgroups": subgroups, "rank_one_cases": rank_one,
        "rank_two_cases": rank_two, "examples": examples,
    }, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

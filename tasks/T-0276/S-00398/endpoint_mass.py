"""Exact finite checks for the collision mass of random linear projections."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product


def coefficient_mass(weight):
    total = sum(weight.values())
    return Fraction(sum(count**2 for count in weight.values()), total**2)


def check_law(r, k, integer_weight):
    """Compare direct endpoint enumeration with a residue-law calculation."""
    assert integer_weight and all(len(c) == k and n > 0 for c, n in integer_weight.items())
    total = sum(integer_weight.values())
    collision_pairs = 0
    for increments in product(range(r), repeat=k):
        counts = Counter()
        for coeff, count in integer_weight.items():
            endpoint = sum(a * b for a, b in zip(coeff, increments)) % r
            counts[endpoint] += count
        collision_pairs += sum(count**2 for count in counts.values())
    direct = Fraction(collision_pairs, r**k * total**2)

    residue_weight = Counter()
    for coeff, count in integer_weight.items():
        residue_weight[tuple(x % r for x in coeff)] += count
    q = coefficient_mass(residue_weight)
    predicted = Fraction(1, r) + Fraction(r - 1, r) * q
    assert direct == predicted, (r, k, integer_weight, direct, predicted)
    return direct, q


def main():
    cases = 0
    for r in (2, 3, 5):
        for k in (0, 1, 2):
            vectors = list(product(range(r), repeat=k))
            for samples in combinations_with_replacement(vectors, 3):
                check_law(r, k, Counter(samples))
                cases += 1

    uniform, q_uniform = check_law(5, 1, {(-1,): 1, (1,): 1})
    biased, q_biased = check_law(5, 1, {(-1,): 1, (1,): 3})
    assert (uniform, q_uniform) == (Fraction(3, 5), Fraction(1, 2))
    assert (biased, q_biased) == (Fraction(7, 10), Fraction(5, 8))

    signed_walk = {(-3,): 1, (-1,): 3, (1,): 3, (3,): 1}
    aliased, q_alias = check_law(3, 1, signed_walk)
    unmerged = Fraction(1, 3) + Fraction(2, 3) * coefficient_mass(signed_walk)
    assert (aliased, q_alias, unmerged) == (Fraction(9, 16), Fraction(11, 32), Fraction(13, 24))

    print(json.dumps({
        "ok": True,
        "three_draw_histograms": cases,
        "uniform_signed": str(uniform),
        "biased_signed": str(biased),
        "aliased_signed_walk": str(aliased),
        "unmerged_prediction": str(unmerged),
    }, separators=(",", ":")))


if __name__ == "__main__":
    main()

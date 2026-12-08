"""Enumerate short Weierstrass models and scaling orbits over three prime fields."""

from dataclasses import dataclass
from fractions import Fraction
from math import gcd


@dataclass(frozen=True)
class Orbit:
    representative: tuple[int, int]
    members: frozenset[tuple[int, int]]
    stabilizer: tuple[int, ...]


def scale(p, pair, u):
    a, b = pair
    return (a * pow(u, 4, p) % p, b * pow(u, 6, p) % p)


def scaling_orbits(p):
    pairs = {(a, b) for a in range(p) for b in range(p)}
    singular = {(a, b) for a, b in pairs if (4 * a**3 + 27 * b**2) % p == 0}
    assert singular == {(-3 * t**2 % p, 2 * t**3 % p) for t in range(p)}
    assert len(singular) == p
    nonsingular = pairs - singular
    units = range(1, p)
    remaining = set(nonsingular)
    orbits = []
    while remaining:
        pair = min(remaining)
        members = frozenset(scale(p, pair, u) for u in units)
        stabilizer = tuple(u for u in units if scale(p, pair, u) == pair)
        assert members <= remaining and len(members) * len(stabilizer) == p - 1
        for member in members:
            assert {scale(p, member, u) for u in units} == members
            assert tuple(u for u in units if scale(p, member, u) == member) == stabilizer
        orbits.append(Orbit(pair, members, stabilizer))
        remaining -= members
    return nonsingular, orbits


def compare_measures(p, nonsingular, orbits, nonzero_b):
    pairs = {pair for pair in nonsingular if not nonzero_b or pair[1] != 0}
    classes = [orbit for orbit in orbits if orbit.representative in pairs]
    pair_stabilizers = {
        member: len(orbit.stabilizer) for orbit in classes for member in orbit.members
    }
    assert pairs == set(pair_stabilizers)
    assert sum(len(orbit.members) for orbit in classes) == len(pairs)

    # Over p > 3, a=0 is equivalent to j=0 on the nonsingular locus.
    zero_models = sum(a == 0 for a, b in pairs)
    zero_classes = sum(orbit.representative[0] == 0 for orbit in classes)
    model_mean = Fraction(zero_models, len(pairs))
    class_mean = Fraction(zero_classes, len(classes))
    weight_sum = sum(pair_stabilizers.values())
    weighted_zero_sum = sum(s for (a, b), s in pair_stabilizers.items() if a == 0)
    mean_stabilizer = Fraction(weight_sum, len(pairs))
    weighted_mean = Fraction(weighted_zero_sum, len(pairs)) / mean_stabilizer

    # Every orbit receives exactly the same total mass after weighting its
    # coefficient pairs by their stabilizer order. Normalize across this scope.
    for orbit in classes:
        orbit_weight = sum(pair_stabilizers[member] for member in orbit.members)
        assert Fraction(orbit_weight, weight_sum) == Fraction(1, len(classes))
    assert weighted_mean == class_mean

    # Independent counts: generic j values have two twists, j=0 has gcd(6,p-1)
    # twists, and j=1728 has gcd(4,p-1). The last locus is excluded when b!=0.
    expected_models = (p - 1) ** 2 if nonzero_b else p * (p - 1)
    exceptional_zero = gcd(6, p - 1)
    exceptional_1728 = 0 if nonzero_b else gcd(4, p - 1)
    expected_classes = 2 * (p - 2) + exceptional_zero + exceptional_1728
    assert (len(pairs), zero_models) == (expected_models, p - 1)
    assert (len(classes), zero_classes) == (expected_classes, exceptional_zero)
    assert model_mean == Fraction(p - 1, expected_models)
    assert class_mean == Fraction(exceptional_zero, expected_classes)
    assert mean_stabilizer == Fraction((p - 1) * expected_classes, expected_models)
    return (len(pairs), len(classes), model_mean, class_mean, mean_stabilizer, weighted_mean)


def main():
    print("p scope models classes P_model(j=0) P_class(j=0) E_model[stab] corrected")
    for p in (7, 11, 13):
        nonsingular, orbits = scaling_orbits(p)
        for nonzero_b in (False, True):
            result = compare_measures(p, nonsingular, orbits, nonzero_b)
            print(p, "b!=0" if nonzero_b else "all", *result)


if __name__ == "__main__":
    main()

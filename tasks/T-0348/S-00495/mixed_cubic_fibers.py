#!/usr/bin/env python3
"""Verify exact fiber counts of x^3+a*x on small disks x=0 mod p."""

import json
from collections import Counter


def capped_valuation(value, prime, level):
    """Return the p-adic valuation, capped at the precision."""
    for valuation in range(level):
        if value % prime:
            return valuation
        value //= prime
    return level


def simple_root(residue, prime, level, polynomial, derivative):
    """Lift one simple residue root to the requested level."""
    root = residue
    modulus = prime
    slope = derivative(residue) % prime
    assert polynomial(residue) % prime == 0 and slope
    inverse_slope = pow(slope, -1, prime)
    for _ in range(1, level):
        quotient, remainder = divmod(polynomial(root), modulus)
        assert remainder == 0
        root += (-quotient * inverse_slope % prime) * modulus
        modulus *= prime
    assert polynomial(root) % modulus == 0
    return root


def quadratic_disk_count(target, prime, level):
    """Count squares on the disk of parameters divisible by p."""
    valuation = capped_valuation(target, prime, level)
    if valuation == level:
        return prime ** (level // 2)
    if valuation == 0 or valuation % 2:
        return 0
    unit = target // prime**valuation
    if pow(unit, (prime - 1) // 2, prime) != 1:
        return 0
    return 2 * prime ** (valuation // 2)


def predicted_layer(prime, level, coefficient, valuation):
    """Return the histogram predicted by the normalized layer formula."""
    modulus = prime**level
    if valuation == level:
        return {0: 1}, Counter({"zero_parameter_layers": 1})

    coefficient_valuation = capped_valuation(coefficient, prime, level)
    common_valuation = min(3 * valuation, coefficient_valuation + valuation)
    if common_valuation >= level:
        return {0: (prime - 1) * prime ** (level - valuation - 1)}, Counter(
            {"collapsed_nonzero_layers": 1}
        )

    normalized_level = level - common_valuation
    normalized_modulus = prime**normalized_level
    cubic_scale = prime ** (3 * valuation - common_valuation)
    linear_divisor = prime ** (common_valuation - valuation)
    linear_scale, remainder = divmod(coefficient, linear_divisor)
    assert remainder == 0
    free_lifts = linear_divisor
    predicted = Counter()
    tallies = Counter()

    def normalized(u):
        return cubic_scale * u**3 + linear_scale * u

    def derivative(u):
        return 3 * cubic_scale * u**2 + linear_scale

    for residue in range(1, prime):
        normalized_residue = normalized(residue) % prime
        target_range = range(normalized_residue, normalized_modulus, prime)
        if derivative(residue) % prime:
            # Hensel gives one normalized root for every compatible target in this branch.
            for target in target_range:
                root = simple_root(
                    residue, prime, normalized_level,
                    lambda u: normalized(u) - target, derivative,
                )
                assert root % prime == residue
                predicted[target * prime**common_valuation] += free_lifts
                tallies["simple_branch_checks"] += 1
            continue

        assert coefficient_valuation == 2 * valuation
        critical = simple_root(
            residue, prime, normalized_level, derivative, lambda u: 6 * cubic_scale * u
        )
        center = normalized(critical) % normalized_modulus
        inverse_scale = pow(3 * cubic_scale * critical, -1, normalized_modulus)
        for target in target_range:
            square_target = (target - center) * inverse_scale % normalized_modulus
            count = quadratic_disk_count(square_target, prime, normalized_level)
            if count:
                predicted[target * prime**common_valuation] += free_lifts * count
                if square_target:
                    tallies["noncentral_critical_hits"] += 1
            tallies["critical_branch_checks"] += 1

    return dict(predicted), tallies


def check_fixture(prime, level, coefficient):
    """Compare every layer histogram with direct enumeration of the original map."""
    modulus = prime**level
    observed = [Counter() for _ in range(level + 1)]
    for x in range(0, modulus, prime):
        valuation = capped_valuation(x, prime, level)
        observed[valuation][(x**3 + coefficient * x) % modulus] += 1

    tallies = Counter()
    for valuation in range(1, level + 1):
        predicted, branch_tallies = predicted_layer(prime, level, coefficient, valuation)
        assert dict(observed[valuation]) == predicted, (prime, level, coefficient, valuation)
        # Equality of sparse dictionaries also checks the zero count of every absent target.
        tallies["target_layer_checks"] += modulus
        tallies.update(branch_tallies)

    return observed, tallies


def main():
    totals = Counter()
    witness = None
    fixture_count = 0
    for prime in (5, 7):
        coefficients = (0, prime, -prime**2, -3 * prime**2, prime**3)
        for level in range(1, 7):
            for coefficient in coefficients:
                observed, tallies = check_fixture(prime, level, coefficient)
                totals.update(tallies)
                fixture_count += 1
                if (prime, level, coefficient) == (5, 5, -25):
                    witness = [layer[1250] for layer in observed[1:]]

    assert witness == [50, 25, 0, 0, 0]
    assert totals["simple_branch_checks"] and totals["critical_branch_checks"]
    assert totals["noncentral_critical_hits"]
    print(json.dumps({
        "ok": True,
        "fixtures": fixture_count,
        "fixture_1250_count": sum(witness),
        "fixture_1250_layers": witness,
        **totals,
    }, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

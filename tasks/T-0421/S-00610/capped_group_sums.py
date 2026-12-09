#!/usr/bin/env python3
"""Verify capped sum distributions by integer DP and character-order inversion."""

import json
from collections import Counter
from itertools import product
from math import comb, gcd, lcm, prod


GROUPS = (
    (), (2,), (3,), (4,), (5,), (6,), (8,), (9,), (12,),
    (2, 2), (2, 4), (3, 3), (2, 2, 2), (3, 9), (3, 5), (2, 3, 6), (4, 4),
)


def divisors(value):
    return [candidate for candidate in range(1, value + 1) if value % candidate == 0]


def mobius(value):
    sign = 1
    prime = 2
    while prime * prime <= value:
        if value % prime == 0:
            value //= prime
            sign = -sign
            if value % prime == 0:
                return 0
        prime += 1
    return -sign if value > 1 else sign


def exact_order_sum(moduli, order, target):
    """Sum conjugated character values over characters of exact order."""
    total = 0
    for divisor in divisors(order):
        image_factors = [gcd(divisor, modulus) for modulus in moduli]
        if all(coordinate % factor == 0 for coordinate, factor in zip(target, image_factors)):
            total += mobius(order // divisor) * prod(image_factors)
    return total


def order_coefficients(size, order, cap, degree_bound, punctured):
    """Expand the numerator and denominator using only integer coefficients."""
    shared = gcd(order, cap + 1)
    numerator_power = size * shared // order
    numerator_step = order * (cap + 1) // shared
    denominator_power = size // order
    coefficients = [0] * (degree_bound + 1)
    for power in range(min(numerator_power, degree_bound // numerator_step) + 1):
        offset = power * numerator_step
        signed_coefficient = (-1) ** power * comb(numerator_power, power)
        for quotient in range((degree_bound - offset) // order + 1):
            coefficients[offset + order * quotient] += (
                signed_coefficient * comb(denominator_power + quotient - 1, quotient)
            )

    if not punctured:
        return coefficients

    # Divide by 1+t+...+t^cap, the contribution of the removed identity label.
    divided = []
    for degree, coefficient in enumerate(coefficients):
        divided.append(coefficient - sum(divided[max(0, degree - cap):degree]))
    return divided


def capped_addition_dp(addition, labels, cap, degree_bound):
    """Count bounded multiplicity vectors with a direct group-addition DP."""
    state = [[0] * len(addition) for _ in range(degree_bound + 1)]
    state[0][0] = 1
    for processed, label in enumerate(labels):
        updated = [[0] * len(addition) for _ in range(degree_bound + 1)]
        add_label = addition[label]
        for degree in range(min(processed * cap, degree_bound) + 1):
            max_additions = min(cap, degree_bound - degree)
            for source, count in enumerate(state[degree]):
                if count:
                    target = source
                    for additions in range(max_additions + 1):
                        updated[degree + additions][target] += count
                        target = add_label[target]
        state = updated
    return state


def total_multiplicity_vectors(support_size, cap, degree):
    """Check totals using inclusion-exclusion on coordinate upper bounds."""
    if not support_size:
        return int(degree == 0)
    return sum(
        (-1) ** chosen * comb(support_size, chosen)
        * comb(degree - chosen * (cap + 1) + support_size - 1, support_size - 1)
        for chosen in range(min(support_size, degree // (cap + 1)) + 1)
    )


class GroupFixture:
    def __init__(self, moduli):
        self.moduli = moduli
        self.elements = list(product(*(range(modulus) for modulus in moduli)))
        self.size = len(self.elements)
        self.index = {element: index for index, element in enumerate(self.elements)}
        self.orders = divisors(lcm(*moduli))
        self.addition = [
            [
                self.index[tuple((x + y) % modulus for x, y, modulus in zip(left, right, moduli))]
                for right in self.elements
            ]
            for left in self.elements
        ]
        self.character_sums = [
            [exact_order_sum(moduli, order, target) for order in self.orders]
            for target in self.elements
        ]
        assert all(
            sum(values) == (self.size if index == 0 else 0)
            for index, values in enumerate(self.character_sums)
        )

    def check_cap(self, cap, puncture, tallies):
        support = [index for index in range(self.size) if index != puncture]
        degree_bound = cap * len(support) + 2
        observed = capped_addition_dp(self.addition, support, cap, degree_bound)
        coefficients = [
            order_coefficients(self.size, order, cap, degree_bound, puncture is not None)
            for order in self.orders
        ]
        if puncture is not None:
            removed = self.elements[puncture]

        tallies["cases"] += 1
        tallies["zero_cap_cases"] += cap == 0
        tallies["unit_cap_cases"] += cap == 1
        tallies["punctured_cases"] += puncture is not None
        tallies["nonidentity_puncture_cases"] += puncture not in (None, 0)
        tallies["empty_support_cases"] += not support
        for degree, observed_distribution in enumerate(observed):
            expected_distribution = []
            for target_index, target in enumerate(self.elements):
                if puncture is not None:
                    shifted = tuple(
                        (value - degree * shift) % modulus
                        for value, shift, modulus in zip(target, removed, self.moduli)
                    )
                    target_index = self.index[shifted]
                class_sums = self.character_sums[target_index]
                numerator = sum(row[degree] * value for row, value in zip(coefficients, class_sums))
                count, remainder = divmod(numerator, self.size)
                assert not remainder and count >= 0
                expected_distribution.append(count)

            assert observed_distribution == expected_distribution, (
                self.moduli, cap, puncture, degree,
            )
            assert sum(observed_distribution) == total_multiplicity_vectors(len(support), cap, degree)
            tallies["degree_distributions"] += 1
            tallies["target_checks"] += self.size
        return observed


def check_klein_even_exceptions(tallies):
    fixture = GroupFixture((2, 2))
    witness = None
    for s in range(1, 13):
        cap = 2 * s - 1
        bound = 4 * cap
        coefficients = order_coefficients(4, 2, cap, bound, False)
        expected_even_zeros = [8 * s // 3 - 2, 16 * s // 3 - 2] if s % 3 == 0 else []
        found_even_zeros = [degree for degree in range(0, bound + 1, 2) if not coefficients[degree]]
        assert found_even_zeros == expected_even_zeros
        observed = fixture.check_cap(cap, None, tallies)
        for degree in range(bound + 1):
            assert (len(set(observed[degree])) == 1) == (
                degree % 2 == 1 or degree in expected_even_zeros
            )
            tallies["klein_uniformity_checks"] += 1
        tallies["klein_even_exceptions"] += len(found_even_zeros)
        if cap == 5:
            witness = observed[6]
    assert witness == [20, 20, 20, 20]
    return witness


def main():
    tallies = Counter()
    for moduli in GROUPS:
        fixture = GroupFixture(moduli)
        punctures = (None, 0) if fixture.size == 1 else (None, 0, fixture.size - 1)
        for cap in (0, 1, 2, 3, 5, 6):
            for puncture in punctures:
                fixture.check_cap(cap, puncture, tallies)
    witness = check_klein_even_exceptions(tallies)
    print(json.dumps({
        "ok": True,
        "groups": len(GROUPS),
        "noncyclic_groups": sum(prod(moduli) != lcm(*moduli) for moduli in GROUPS),
        "klein_cap5_degree6": witness,
        **tallies,
    }, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Verify exact critical y-projection fibers on small Weierstrass disks."""

import json
from collections import Counter
from dataclasses import dataclass
from math import gcd


@dataclass(frozen=True)
class Fixture:
    prime: int
    a: int
    b: int
    x_center: int
    y_center: int
    degree: int

    def cubic(self, x):
        return x**3 + self.a * x + self.b

    def validate(self):
        p = self.prime
        assert p > 3 and all(p % divisor for divisor in range(2, p))
        assert (4 * self.a**3 + 27 * self.b**2) % p
        assert self.cubic(self.x_center) == self.y_center**2
        assert self.y_center % p
        assert 3 * self.x_center**2 + self.a == 0
        if self.degree == 2:
            assert self.x_center % p
        else:
            assert self.degree == 3 and self.x_center == 0 and self.a == 0


def capped_valuation(value, prime, level):
    """Return the valuation of a residue, with zero assigned the precision."""
    for valuation in range(level):
        if value % prime:
            return valuation
        value //= prime
    return level


def predicted_count(value, prime, level, degree):
    """Count solutions of parameter**degree=value with parameter divisible by p."""
    valuation = capped_valuation(value, prime, level)
    if valuation == level:
        return prime ** (level - (level + degree - 1) // degree)
    if valuation == 0 or valuation % degree:
        return 0
    unit = value // prime**valuation
    root_count = gcd(degree, prime - 1)
    if pow(unit, (prime - 1) // root_count, prime) != 1:
        return 0
    return root_count * prime ** ((degree - 1) * (valuation // degree))


def principal_root(value, degree, prime, level):
    """Lift the root congruent to 1 one base-p digit at a time."""
    assert value % prime == 1
    root = 1
    modulus = prime
    for _ in range(1, level):
        quotient, remainder = divmod(value - root**degree, modulus)
        assert remainder == 0
        derivative_inverse = pow(degree * root ** (degree - 1), -1, prime)
        digit = quotient * derivative_inverse % prime
        root += digit * modulus
        modulus *= prime
    assert pow(root, degree, modulus) == value % modulus
    return root


def check_fixture(fixture, levels):
    fixture.validate()
    p = fixture.prime
    d = fixture.degree
    x_center = fixture.x_center
    y_center = fixture.y_center
    x_residue = x_center % p
    y_residue = y_center % p
    previous_level = None
    tallies = Counter()

    for level in levels:
        modulus = p**level
        x_values = range(x_residue, modulus, p)
        y_values = range(y_residue, modulus, p)

        # Enumerate candidates directly by the original curve equation.
        square_table = {y * y % modulus: y for y in y_values}
        assert len(square_table) == len(y_values)
        branch = {x: square_table[fixture.cubic(x) % modulus] for x in x_values}
        observed = Counter(branch.values())
        assert sum(observed.values()) == p ** (level - 1)

        numerator_constant = 3 * x_center if d == 2 else 1
        scale = numerator_constant * pow(2 * y_center, -1, modulus) % modulus
        inverse_scale = pow(scale, -1, modulus)
        parameters = {}

        for y in y_values:
            value = (y - y_center) * inverse_scale % modulus
            expected = predicted_count(value, p, level, d)
            assert observed[y] == expected, (fixture, level, y, observed[y], expected)
            tallies["fiber_checks"] += 1

        for x, y in branch.items():
            shift = (x - x_center) % modulus
            numerator = 3 * x_center + shift if d == 2 else 1
            unit_ratio = numerator * pow(y + y_center, -1, modulus) * inverse_scale
            multiplier = principal_root(unit_ratio % modulus, d, p, level)
            parameter = shift * multiplier % modulus
            assert scale * pow(parameter, d, modulus) % modulus == (y - y_center) % modulus
            assert capped_valuation(parameter, p, level) == capped_valuation(shift, p, level)
            parameters[x] = parameter
            tallies["coordinate_checks"] += 1

        assert set(parameters.values()) == set(range(0, modulus, p))
        if previous_level is not None:
            previous_modulus, previous_branch, previous_parameters = previous_level
            for x, y in branch.items():
                reduced_x = x % previous_modulus
                assert y % previous_modulus == previous_branch[reduced_x]
                assert parameters[x] % previous_modulus == previous_parameters[reduced_x]
                tallies["reduction_checks"] += 1
        previous_level = modulus, branch, parameters

    return tallies


def main():
    fixtures = (
        Fixture(5, -3, 6, 1, 2, 2),
        Fixture(7, -3, 3, 1, 1, 2),
        Fixture(5, 0, 1, 0, 1, 3),
        Fixture(7, 0, 1, 0, 1, 3),
    )
    levels = tuple(range(1, 6))
    totals = Counter()
    for fixture in fixtures:
        totals.update(check_fixture(fixture, levels))

    print(json.dumps({
        "ok": True,
        "fixtures": len(fixtures),
        "levels": list(levels),
        "cube_root_gcds": sorted({gcd(3, f.prime - 1) for f in fixtures if f.degree == 3}),
        **totals,
    }, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

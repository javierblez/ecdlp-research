"""Exact finite intersection corrections for the binary two-center charts."""

import json
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations

from conic_binary_divisors import binary_terms, factors
from conic_binary_near_full import encoded_rows
from conic_profile_root_census import chart_equations
from max_one_binary_four import resultant, to_coefficients
from shared_edge_modular import Extension, Poly, Prime, prime_irreducibles
from two_matching_generic import charts


@cache
def chart_factor_data():
    result = {}
    for chart, (brackets, tests) in zip(charts(), chart_equations()):
        bracket_terms = [binary_terms(polynomial) for polynomial in brackets]
        if any(not terms for terms in bracket_terms):
            continue
        excluded = set().union(*(factors(terms) for terms in bracket_terms))
        incident_tests = defaultdict(int)
        baseline = 0
        for i, polynomial in enumerate(poly for row in tests for poly in row):
            terms = binary_terms(polynomial)
            if not terms:
                baseline |= 1 << i
            for factor in factors(terms):
                incident_tests[factor] |= 1 << i
        rows = []
        for factor in sorted(excluded | incident_tests.keys()):
            bits = incident_tests[factor]
            forbidden = factor in excluded
            total = None if forbidden else (baseline | bits).bit_count()
            rows.append((encoded_rows(factor), forbidden, bits, total))
        result[chart] = baseline, tuple(rows)
    return result


def intersection_parameters(rows):
    vertical = {row[0] for row, *_ in rows if len(row) == 1}
    horizontal = sorted(row for row, *_ in rows if len(row) > 1)
    univariate = vertical | {resultant(f, g) for f, g in combinations(horizontal, 2)}
    assert 0 not in univariate
    ring = Poly(Prime(2))
    return tuple(sorted({factor for label in univariate
                         for factor in prime_irreducibles(ring, to_coefficients(label))}))


def disjoint_cells(ring, specialized):
    """Partition algebraic root sets, keeping a bit for each incident factor."""
    cells = []
    always = 0
    for i, polynomial in enumerate(specialized):
        flag = 1 << i
        if not polynomial:
            always |= flag
            continue
        if len(polynomial) == 1:
            continue
        remaining = ring.radical(polynomial)
        split = []
        for cell, bits in cells:
            overlap = ring.gcd(cell, remaining)
            if len(overlap) == 1:
                split.append((cell, bits))
                continue
            without = ring.quotient(cell, overlap)
            if len(without) > 1:
                split.append((without, bits))
            split.append((overlap, bits | flag))
            remaining = ring.quotient(remaining, overlap)
        if len(remaining) > 1:
            split.append((remaining, flag))
        cells = split
    assert always.bit_count() <= 1
    return ((cell, bits | always) for cell, bits in cells if (bits | always).bit_count() >= 2)


def root_degree_counts(ring, squarefree):
    """How many geometric roots have each degree over the coefficient field."""
    variable = (ring.f.zero, ring.f.one)
    reduced = squarefree
    power = variable
    for degree in range(1, len(squarefree)):
        power = ring.powmod(power, ring.f.size, squarefree)
        roots = ring.gcd(reduced, ring.add(power, ring.neg(variable)))
        if len(roots) > 1:
            yield degree, len(roots) - 1
            reduced = ring.quotient(reduced, roots)
            if len(reduced) == 1:
                break
    assert len(reduced) == 1


def chart_intersections(baseline, rows):
    base = Poly(Prime(2))
    degrees = defaultdict(Counter)
    parameters = intersection_parameters(rows)
    for minimal in parameters:
        field = Extension(base, minimal)
        ring = Poly(field)
        d = len(minimal) - 1
        specialized = [ring.trim(field.evaluate_a(to_coefficients(c)) for c in row)
                       for row, *_ in rows]
        for cell, mask in disjoint_cells(ring, specialized):
            changes = Counter({baseline.bit_count(): mask.bit_count() - 1})
            all_tests = baseline
            admissible = True
            for i, (_, forbidden, tests, total) in enumerate(rows):
                if mask >> i & 1:
                    admissible &= not forbidden
                    all_tests |= tests
                    if total is not None:
                        changes[total] -= 1
            if admissible:
                changes[all_tests.bit_count()] += 1
            for relative, roots in root_degree_counts(ring, cell):
                for count, value in changes.items():
                    if value:
                        degrees[count][d * relative] += d * roots * value
    return {
        "first_parameter_degrees": dict(sorted(Counter(len(poly) - 1 for poly in parameters).items())),
        "corrections": {total: dict(sorted((d, n) for d, n in rows.items() if n))
                        for total, rows in sorted(degrees.items()) if any(rows.values())},
    }


@cache
def correction_tables():
    return {name: chart_intersections(*data) for name, data in chart_factor_data().items()}


def correction(name, total, m):
    return sum(count for d, count in correction_tables()[name]["corrections"].get(total, {}).items()
               if m % d == 0)


if __name__ == "__main__":
    print(json.dumps({"ok": True, "charts": correction_tables()}, sort_keys=True))

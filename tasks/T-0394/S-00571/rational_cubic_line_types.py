"""Exhaustive projective-line splitting types on small smooth Weierstrass cubics."""

import json
from collections import Counter
from math import comb


FIELDS = (5, 7, 11, 13)
TYPES = (
    "three_distinct_rational", "ordinary_tangent", "flex",
    "rational_and_irreducible_quadratic", "irreducible_cubic",
)
TYPE_FROM_RATIONAL_MULTIPLICITIES = {
    (1, 1, 1): "three_distinct_rational",
    (1, 2): "ordinary_tangent",
    (3,): "flex",
    (1,): "rational_and_irreducible_quadratic",
    (): "irreducible_cubic",
}


def projective_lines(prime):
    """Normalize each line coefficient vector by its first nonzero coefficient."""
    for middle in range(prime):
        for last in range(prime):
            yield (1, middle, last)
    for last in range(prime):
        yield (0, 1, last)
    yield (0, 0, 1)


def coordinate_forms(line, prime):
    """Return the X, Y, Z forms in a basis of the line's two-dimensional kernel."""
    pivot = next(index for index, value in enumerate(line) if value)
    vectors = []
    for free in range(3):
        if free == pivot:
            continue
        vector = [0, 0, 0]
        vector[free] = 1
        vector[pivot] = -line[free] % prime
        vectors.append(vector)
    return tuple(zip(*vectors))


def multiply(first, second):
    result = [0] * (len(first) + len(second) - 1)
    for left_index, left in enumerate(first):
        for right_index, right in enumerate(second):
            result[left_index + right_index] += left * right
    return result


def restricted_cubic(line, prime, a, b):
    x, y, z = coordinate_forms(line, prime)
    y_squared_z = multiply(multiply(y, y), z)
    x_cubed = multiply(multiply(x, x), x)
    z_squared = multiply(z, z)
    x_z_squared = multiply(x, z_squared)
    z_cubed = multiply(z_squared, z)
    return tuple(
        (left - cube - a * mixed - b * z_cube) % prime
        for left, cube, mixed, z_cube in zip(y_squared_z, x_cubed, x_z_squared, z_cubed)
    )


def finite_root_order(cubic, point, prime):
    """First nonzero coefficient after expanding the dehomogenized cubic at point."""
    for order in range(4):
        coefficient = sum(
            cubic[index] * comb(index, order) * pow(point, index - order, prime)
            for index in range(order, 4)
        )
        if coefficient % prime:
            return order
    raise AssertionError("A line restriction cannot be the zero cubic")


def line_type(cubic, prime):
    degree = max(index for index, coeff in enumerate(cubic) if coeff)
    multiplicities = [finite_root_order(cubic, point, prime) for point in range(prime)]
    multiplicities.append(3 - degree)
    rational = tuple(sorted(order for order in multiplicities if order))
    return TYPE_FROM_RATIONAL_MULTIPLICITIES[rational]


def point_and_torsion_counts(prime, a, b):
    point_count = 1
    torsion_count = 1
    for x in range(prime):
        for y in range(prime):
            if (y * y - (x * x * x + a * x + b)) % prime:
                continue
            point_count += 1
            if y == 0:
                continue
            # A nonidentity point is 3-torsion exactly when its double is its negative.
            slope = (3 * x * x + a) * pow(2 * y % prime, -1, prime) % prime
            doubled_x = (slope * slope - 2 * x) % prime
            doubled_y = (slope * (x - doubled_x) - y) % prime
            torsion_count += int((doubled_x, doubled_y) == (x, -y % prime))
    return point_count, torsion_count


def exact_quotient(numerator, denominator):
    result, remainder = divmod(numerator, denominator)
    if remainder:
        raise AssertionError(("nonintegral predicted count", numerator, denominator))
    return result


def expected_counts(q, n, t):
    return {
        "three_distinct_rational": exact_quotient(n * n - 3 * n + 2 * t, 6),
        "ordinary_tangent": n - t,
        "flex": t,
        "rational_and_irreducible_quadratic": n * q - comb(n, 2),
        "irreducible_cubic": q * q + q + 1 - n * (q + 1) + exact_quotient(n * n - t, 3),
    }


def main():
    curves_checked = 0
    lines_checked = 0
    infinity_flex_checks = 0
    curves_by_torsion = Counter()
    totals = Counter(dict.fromkeys(TYPES, 0))
    for prime in FIELDS:
        for a in range(prime):
            for b in range(prime):
                if (4 * a**3 + 27 * b**2) % prime == 0:
                    continue
                n, t = point_and_torsion_counts(prime, a, b)
                found = Counter(dict.fromkeys(TYPES, 0))
                for line in projective_lines(prime):
                    category = line_type(restricted_cubic(line, prime, a, b), prime)
                    found[category] += 1
                    lines_checked += 1
                    if line == (0, 0, 1):
                        if category != "flex":
                            raise AssertionError(("line at infinity", prime, a, b, category))
                        infinity_flex_checks += 1
                predicted = expected_counts(prime, n, t)
                if dict(found) != predicted:
                    raise AssertionError((prime, a, b, n, t, dict(found), predicted))
                curves_checked += 1
                curves_by_torsion[t] += 1
                totals.update(found)
    print(json.dumps({
        "ok": True,
        "field_sizes": FIELDS,
        "curves_checked": curves_checked,
        "lines_checked": lines_checked,
        "infinity_flex_checks": infinity_flex_checks,
        "curves_by_rational_3_torsion": dict(curves_by_torsion),
        "line_counts_by_type": dict(totals),
    }, sort_keys=True))


if __name__ == "__main__":
    main()

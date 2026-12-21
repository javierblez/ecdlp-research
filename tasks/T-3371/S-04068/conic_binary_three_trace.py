"""Exact affine point counts for binary total-three divisors on the shared and long charts."""

import argparse
from collections import Counter
from functools import cache
from itertools import permutations, product

from conic_binary_divisors import load_catalogue
from seven_centers_three_chart_binary import divide, mul, poly_factors
from t1000_binary_witnesses import BinaryField


def bivariate_product(left, right):
    out = set()
    for i, j in left:
        for u, v in right:
            out ^= {(i + u, j + v)}
    return out


@cache
def bivariate_power(poly, exponent):
    if exponent == 0:
        return {(0, 0)}
    return bivariate_product(poly, bivariate_power(poly, exponent - 1))


def substitute(eq, first, second):
    out = set()
    for i, j in eq:
        out ^= bivariate_product(bivariate_power(tuple(first), i), bivariate_power(tuple(second), j))
    return out


@cache
def torus_bases():
    return sorted(((u, v, r, s) for u, v, r, s in product(range(-2, 3), repeat=4)
                   if abs(u * s - v * r) == 1), key=lambda x: sum(map(abs, x)))


def small_pencils(eq):
    forms = [{(1, 0)}, {(0, 1)}, {(1, 0), (0, 1)}]
    best = None
    result = None
    seen = set()
    for first, second in permutations(forms, 2):
        for c, d in product((False, True), repeat=2):
            affine = frozenset(substitute(eq, first | ({(0, 0)} if c else set()),
                                         second | ({(0, 0)} if d else set())))
            if affine in seen:
                continue
            seen.add(affine)
            for u, v, r, s in torus_bases():
                image = [(u * i + v * j, r * i + s * j) for i, j in affine]
                height = max(y for _, y in image) - min(y for _, y in image)
                if height not in (1, 2):
                    continue
                xmin = min(x for x, _ in image)
                ymin = min(y for _, y in image)
                cols = tuple(sum(1 << (x - xmin) for x, y in image if y - ymin == k)
                             for k in range(height + 1))
                # Prefer linear or purely inseparable fiber equations, then small AS coefficients.
                degree_cost = int(height == 2 and cols[1] != 0)
                score = (degree_cost, sum(a.bit_length() for a in cols),
                         sum(a.bit_count() for a in cols), len(affine))
                if best is None or score < best:
                    best = score
                    affine_map = (tuple(sorted(first | ({(0, 0)} if c else set()))),
                                  tuple(sorted(second | ({(0, 0)} if d else set()))))
                    result = affine, cols, (u, v, r, s), affine_map
    if result is None:
        raise ValueError(f'no quadratic pencil for {sorted(eq)}')
    return result


def catalogue():
    data = load_catalogue()
    return {name: [(i, tuple(map(tuple, r['equation']))) for i, r in enumerate(chart['curves'])
                   if sum(r['profile']) == 3] for name, chart in data['charts'].items()
            if name in ('different_shared', 'different_long_path')}


def degree(binary):
    return binary.bit_length() - 1


def reduce_fraction(a, b):
    x, y = a, b
    while y:
        x, y = y, divide(x, y)[1]
    return divide(a, x)[0], divide(b, x)[0]


def pole_orders(numerator, denominator):
    orders = {}
    if degree(numerator) > degree(denominator):
        orders[0] = degree(numerator) - degree(denominator)
    remaining = denominator
    for prime in sorted(poly_factors(denominator)):
        order = 0
        while True:
            quotient, remainder = divide(remaining, prime)
            if remainder:
                break
            order += 1
            remaining = quotient
        orders[prime] = order
    return orders


def reduced_as(a, b, c):
    # AS shift H/b; all original pole orders are at most twice the allowed order of H/b.
    ac = mul(a, c)
    best = None
    for h in range(1 << (max(degree(b), (degree(ac) + 1) // 2) + 1)):
        f, den = reduce_fraction(ac ^ mul(h, h) ^ mul(h, b), mul(b, b))
        poles = pole_orders(f, den)
        if any(order % 2 == 0 for order in poles.values()):
            continue
        score = (degree(den) + degree(f), den.bit_count() + f.bit_count(), den, f)
        if best is None or score < best[0]:
            best = (score, (f, den), h)
    assert best is not None, (a, b, c)
    return best[1], best[2]


@cache
def field_for_modulus(modulus):
    return BinaryField(modulus)


@cache
def field_for_degree(d):
    return field_for_modulus(next(p for p in range(1 << d, 2 << d) if poly_factors(p) == {p}))


def evaluate(f, x, field):
    answer = 0
    for j in reversed(range(f.bit_length())):
        answer = field.multiply(answer, x) ^ ((f >> j) & 1)
    return answer


def inverse(x, field):
    power = field.size - 2
    acc = 1
    while power:
        if power % 2:
            acc = field.multiply(acc, x)
        x = field.multiply(x, x)
        power //= 2
    return acc


def absolute_trace(x, field):
    total = 0
    for _ in range(degree(field.size)):
        total ^= x
        x = field.multiply(x, x)
    assert total in (0, 1)
    return total


def as_fiber(reduced, field, x):
    """Fiber counts over current residue field and its quadratic extension, also at infinity."""
    f, denominator = reduced
    if x is None:
        if degree(f) > degree(denominator):
            return (1, 1)
        value = int(degree(f) == degree(denominator))
    else:
        den = evaluate(denominator, x, field)
        if not den:
            return (1, 1)
        value = field.multiply(evaluate(f, x, field), inverse(den, field))
    return (2 * (1 - absolute_trace(value, field)), 2)


@cache
def l_polynomial(reduced):
    poles = pole_orders(*reduced)
    different = sum((degree(p) if p else 1) * (e + 1) for p, e in poles.items())
    assert different > 0 and different % 2 == 0
    genus = (different - 2) // 2
    coeff = [1] + [0] * (2 * genus)
    traces = []
    for m in range(1, genus + 1):
        field = field_for_degree(m)
        points = sum(as_fiber(reduced, field, x)[0] for x in range(field.size))
        points += as_fiber(reduced, field, None)[0]
        traces.append(field.size + 1 - points)
        v = -sum(coeff[m - i - 1] * t for i, t in enumerate(traces))
        assert v % m == 0
        coeff[m] = v // m
    for j in range(genus):
        coeff[2 * genus - j] = 2 ** (genus - j) * coeff[j]
    return tuple(coeff)


def axis_correction(eq):
    result = Counter()
    for axis in (0, 1):
        fiber = sum(1 << p[1-axis] for p in eq if p[axis] == 0)
        assert fiber
        for prime in poly_factors(fiber):
            result[degree(prime)] += degree(prime)
    result[1] -= int((0, 0) not in eq)
    return result


def torus_fiber(columns, field, x):
    coeff = [evaluate(pol, x, field) for pol in columns]
    c, b = coeff[:2]
    a = coeff[2] if len(coeff) == 3 else 0
    if not a:
        assert b or c
        hit = int(bool(b and c))
        return (hit, hit)
    if not b:
        hit = int(bool(c))
        return (hit, hit)
    f = field.multiply(field.multiply(a, c), inverse(field.multiply(b, b), field))
    return (2 * (1 - absolute_trace(f, field)) - int(not c), 2 - int(not c))


@cache
def certify_curve(equation, extra_blowup=False):
    correction = Counter()
    if extra_blowup:
        # a = x*y, b = y gives a bijection on the open torus.
        original = set(equation)
        image = [(i, i + j) for i, j in original]
        low = min(j for _, j in image)
        equation = {(i, j - low) for i, j in image}
        correction.update(axis_correction(original))
        correction.subtract(axis_correction(equation))
    affine, cols, torus_matrix, affine_map = small_pencils(equation)
    correction.update(axis_correction(affine))
    reduced = None
    h = None
    components = {1: 1}
    characteristic_poly = (1,)
    if len(cols) == 3 and cols[1]:
        reduced, h = reduced_as(*reversed(cols))
        if reduced == (1, 1):
            components = {2: 2}
        elif reduced == (0, 1):
            components = {1: 2}
        else:
            characteristic_poly = l_polynomial(reduced)
    correction.update(components)  # +1 on each defined projective component
    exceptional = {0, 2}  # infinity and x=0
    for pol in cols:
        if pol:
            exceptional |= poly_factors(pol)
    if reduced:
        exceptional |= poly_factors(reduced[1])
    for prime in exceptional:
        d = degree(prime) if prime else 1
        field = field_for_modulus(prime if prime else 2)
        x = divide(2, prime)[1] if prime else None
        projective = as_fiber(reduced, field, x) if reduced else (1, 1)
        open_torus = (0, 0) if prime in (0, 2) else torus_fiber(cols, field, x)
        odd, even = (s - t for s, t in zip(open_torus, projective))
        correction[d] += d * odd
        correction[2 * d] += d * (even - odd)
    coordinate_maps = {'affine': affine_map, 'torus': torus_matrix, 'initial_blowup': extra_blowup}
    return (components, {k: v for k, v in correction.items() if v}, characteristic_poly,
            cols, reduced, h, coordinate_maps)


def frobenius_trace(polynomial, m):
    """Power sum for the reciprocal roots of a numerator L(T)."""
    d = len(polynomial) - 1
    traces = [d]
    for k in range(1, m + 1):
        if k <= d:
            value = -k * polynomial[k]
            value -= sum(polynomial[j] * traces[k-j] for j in range(1, k))
        else:
            value = -sum(polynomial[j] * traces[k-j] for j in range(1, d + 1))
        traces.append(value)
    return traces[m]


def affine_prediction(certificate, m):
    components, correction, polynomial, *_ = certificate
    return (2 ** m * sum(count for d, count in components.items() if m % d == 0)
            + sum(count for d, count in correction.items() if m % d == 0)
            - frobenius_trace(polynomial, m))


def affine_sums(m):
    delta2 = int(m % 2 == 0)
    delta3 = int(m % 3 == 0)
    t2 = frobenius_trace((1, 2, 2), m)
    t1 = frobenius_trace((1, 1, 2), m)
    genus2 = frobenius_trace((1, 3, 5, 6, 4), m)
    q = 2 ** m
    return {'different_shared': (25 + 6 * delta2) * q - 22 - 18 * delta2 - 6 * delta3 - 6 * t2,
            'different_long_path': ((30 + 4 * delta2) * q - 2 - 36 * delta2 - 12 * delta3
                                    - 6 * t2 - 3 * t1 - 2 * genus2)}


def direct_check(m, curves):
    field = field_for_degree(m)
    q = field.size
    table = [[field.multiply(i, j) for j in range(q)] for i in range(q)]
    powers = [[1, i, table[i][i], table[table[i][i]][i], table[table[i][i]][table[i][i]]]
              for i in range(q)]
    for name, rows in curves.items():
        counts = [0] * len(rows)
        for pa in powers:
            for pb in powers:
                for k, (_, equation) in enumerate(rows):
                    value = 0
                    for i, j in equation:
                        value ^= table[pa[i]][pb[j]]
                    if not value:
                        counts[k] += 1
        expected = [affine_prediction(certify_curve(eq, name == 'different_long_path' and i == 39), m)
                    for i, eq in rows]
        assert counts == expected, (m, name, counts, expected)
        assert sum(counts) == affine_sums(m)[name]


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--models', action='store_true', help='display each divisor certificate')
    parser.add_argument('--through', type=int, default=8, help='last extension degree in the direct check')
    args = parser.parse_args()
    curves = catalogue()
    if args.models:
        for name, rows in curves.items():
            for i, equation in rows:
                result = certify_curve(equation, name == 'different_long_path' and i == 39)
                print(name, i, result)
    for m in range(1, args.through + 1):
        direct_check(m, curves)
        print(m, affine_sums(m))

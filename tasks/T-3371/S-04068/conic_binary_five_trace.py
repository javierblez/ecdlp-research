"""Verify the nine binary five-center divisors, their genera and affine counts."""

from math import comb

from conic_binary_divisors import load_catalogue
from seven_centers_three_chart_binary import mul
from t1000_binary_witnesses import BinaryField


class Rational:
    """Fractions of univariate binary polynomials, with coefficient masks."""

    def __init__(self, numerator, denominator=1):
        if not denominator:
            raise ZeroDivisionError
        self.numerator = numerator
        self.denominator = denominator

    def __add__(self, other):
        return Rational(mul(self.numerator, other.denominator) ^ mul(other.numerator, self.denominator),
                        mul(self.denominator, other.denominator))

    def __mul__(self, other):
        return Rational(mul(self.numerator, other.numerator), mul(self.denominator, other.denominator))

    def __eq__(self, other):
        return mul(self.numerator, other.denominator) == mul(other.numerator, self.denominator)


def trace(m):
    previous, current = 2, -2
    for _ in range(m):
        previous, current = current, -2 * current - 2 * previous
    return previous


def divisor_rows():
    charts = load_catalogue()['charts']
    equations = {}
    for name, chart in charts.items():
        if chart is None:
            continue
        assert sum(chart['baseline']) != 5
        for row in chart['curves']:
            if sum(row['profile']) != 5:
                continue
            assert row['profile'] == [0, 0, 1, 1, 1, 1, 1] and row['orbit_length'] == 1
            equations.setdefault(name, []).append(row['equation'])
    assert {name: len(rows) for name, rows in equations.items()} == {
        'different_shared': 4, 'different_long_path': 5}
    return equations['different_shared'], equations['different_long_path']


def certify_models(shared, long_path):
    b, one, x = Rational(2), Rational(1), Rational(1, 3)
    inverse_b = Rational(1, 2)
    x2 = x * x
    x3 = x2 * x
    elliptic = x3 + x
    # Pair (shift, reduced right side) for y=A*a/B, where A*a²+B*a+C=0.
    transformations = (
        None, None, (x, inverse_b), (x, b),
        None, (x, inverse_b), (x3 + x2 + x, elliptic),
        (x2, elliptic), (x2 + x, one + x),
    )
    for equation, transform in zip(shared + long_path, transformations, strict=True):
        columns = [sum(1 << j for i, j in equation if i == degree) for degree in range(3)]
        assert all(i <= 2 for i, j in equation)
        c, linear, quadratic = columns
        if transform is None:
            assert linear and not quadratic
            continue
        assert linear and quadratic
        shift, target = transform
        rhs = Rational(mul(quadratic, c), mul(linear, linear))
        assert rhs + shift * shift + shift == target


def affine_census(m, equations):
    moduli = (0, 3, 7, 11, 19, 37, 67, 131, 283)
    field = BinaryField(moduli[m])
    q = 2 ** m
    table = [[field.multiply(i, j) for j in range(q)] for i in range(q)]
    powers = [[1, i, table[i][i], table[table[i][i]][i], table[table[i][i]][table[i][i]]]
              for i in range(q)]
    counts = [0] * len(equations)
    elliptic_points = 1  # The unique point at infinity on the smooth cubic.
    for pa in powers:
        for pb in powers:
            if pa[2] ^ pa[1] ^ pb[3] ^ pb[1] == 0:
                elliptic_points += 1
            for idx, eq in enumerate(equations):
                value = 0
                for i, j in eq:
                    value ^= table[pa[i]][pb[j]]
                if value == 0:
                    counts[idx] += 1
    indicator = int(m % 2 == 0)
    t = trace(m)
    assert elliptic_points == q + 1 - t
    assert counts == [q - 1, q - 1, q - 1 - 2 * indicator, q - 2 * indicator,
                      q, q - 2 * indicator, q - t - 1, q - t - 1, q + 1 - 2 * indicator]
    return counts


if __name__ == '__main__':
    shared, long_path = divisor_rows()
    certify_models(shared, long_path)
    for degree in range(1, 9):
        counts = affine_census(degree, shared + long_path)
        print(f'm={degree} t={trace(degree)} shared={sum(counts[:4])} long={sum(counts[4:])}')
    assert 5040 * (2 + 5) // (2 * comb(5, 2)) == 1764
    assert 5040 // comb(5, 2) == 504

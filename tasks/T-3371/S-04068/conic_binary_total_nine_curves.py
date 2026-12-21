"""Birational certificates and affine point counts for binary total-nine divisors."""

from collections import Counter
import json

from conic_binary_divisors import load_catalogue
from max_one_binary_four import scalar_gcd
from seven_centers_three_chart_binary import divide, mul, poly_factors
from t1000_centers import Field


T = 2  # Bit-vector polynomial t over F2.


def rational(num, den):
    assert den
    g = scalar_gcd(num, den)
    return divide(num, g)[0], divide(den, g)[0]


def rational_add(f, g):
    a, b = f
    c, d = g
    return rational(mul(a, d) ^ mul(c, b), mul(b, d))


def as_shift(f):
    num, den = f
    return rational(mul(num, num) ^ mul(num, den), mul(den, den))


def at_binary(f, t):
    return (f & 1) if t == 0 else (f.bit_count() & 1)


def affine_graph_count(den):
    q_constant = parity = 0
    factors = sorted(tuple(poly_factors(den)))
    for factor in factors:
        degree = factor.bit_length() - 1
        if degree == 1:
            q_constant -= 1
        else:
            assert degree == 2, (den, factor)
            q_constant -= 1
            parity -= 1
    return q_constant, parity, factors


def affine_as_count(a, b, c, normal):
    """Return N=q+constant+parity*(-1)^m for a quadratic in the fiber."""
    kind, pole, e = normal
    degenerate = sorted(set(poly_factors(mul(a, b))))
    assert set(degenerate) <= {2, 3}, (a, b, c, degenerate)
    bad = [root for root in (0, 1) if not at_binary(a, root) or not at_binary(b, root)]
    if kind == 'reciprocal':
        assert pole in bad
        # Sum over the projective-affine parameter domain of the AS RHS.
        constant, parity = ((0, -1) if e else (-1, 0))
    else:
        constant = parity = 0
    for root in bad:
        # Each degenerate fiber of the original equation has exactly one point.
        assert at_binary(a, root) or at_binary(b, root), (a, b, c, root)
        if kind == 'reciprocal' and root == pole:
            continue
        residual = (root if kind == 'linear' else 1) ^ e
        if residual:
            parity -= 1
        else:
            constant -= 1
    return constant, parity, bad


def quadratic_normal_form(a, b, c):
    rhs = rational(mul(a, c), mul(b, b))
    normal_forms = [('linear', None, e, (T ^ e, 1)) for e in (0, 1)]
    normal_forms += [('reciprocal', d, e, rational(mul(e, T ^ d) ^ 1, T ^ d))
                     for d in (0, 1) for e in (0, 1)]
    # All needed shifts have denominator dividing B and are finite at infinity.
    for numerator in range(1 << b.bit_length()):
        shift = rational(numerator, b)
        reduced = rational_add(rhs, as_shift(shift))
        for kind, pole, e, target in normal_forms:
            if reduced == target:
                return (kind, pole, e), rhs, shift, target
    raise AssertionError((a, b, c, rhs))


def using_parameter(equation, parameter):
    coeffs = [0] * (1 + max(exponents[1 - parameter] for exponents in equation))
    for powers in equation:
        coeffs[powers[1 - parameter]] ^= 1 << powers[parameter]
    return coeffs


def analyze_curve(name, index, equation):
    # Prefer a linear projection, and otherwise use b as the free parameter.
    to_a = using_parameter(equation, 0)
    to_b = using_parameter(equation, 1)
    parameter, coeffs = ('a', to_a) if len(to_a) == 2 else ('b', to_b)
    record = {'chart': name, 'index': index, 'equation': equation,
              'genus': 0, 'parameter': parameter, 'fiber_coefficients': coeffs}
    if len(coeffs) == 2 or (len(coeffs) == 3 and not coeffs[1]):
        assert scalar_gcd(coeffs[-1], coeffs[0]) == 1
        if len(coeffs) == 3:
            pair = coeffs[-1] | coeffs[0]
            assert any(pair >> power & 1 for power in range(1, pair.bit_length(), 2))
        constant, parity, factors = affine_graph_count(coeffs[-1])
        record.update({'kind': 'linear' if len(coeffs) == 2 else 'inseparable_quadratic',
                       'exception_polynomials': factors})
    else:
        assert len(coeffs) == 3 and coeffs[1]
        c, b, a = coeffs
        form, rhs, shift, target = quadratic_normal_form(a, b, c)
        constant, parity, bad = affine_as_count(a, b, c, form)
        record.update({'kind': 'artin_schreier', 'rhs': rhs, 'shift': shift,
                       'normal_rhs': target, 'normal_form': form, 'exception_parameters': bad})
    record['affine_count'] = [constant, parity]
    return record


def census():
    data = load_catalogue()
    records = []
    for name, chart in data['charts'].items():
        if chart:
            for index, row in enumerate(chart['curves']):
                if sum(row['profile']) != 9:
                    continue
                assert row['orbit_length'] == 1
                records.append(analyze_curve(name, index, row['equation']))
    assert Counter(row['chart'] for row in records) == {
        'same_cycle': 6, 'different_shared': 4, 'different_four_cycle': 28, 'different_long_path': 2,
    }
    summaries = {}
    for chart in dict.fromkeys(row['chart'] for row in records):
        here = [row for row in records if row['chart'] == chart]
        by_count = Counter(tuple(row['affine_count']) for row in here)
        summaries[chart] = {'curve_count': len(here), 'affine_count_types': sorted(by_count.items()),
                            'sum_affine_count_offsets': [sum(row['affine_count'][i] for row in here) for i in (0, 1)]}
    return {'ok': True, 'count_encoding': 'N(2^m) = 2^m + first coefficient + second coefficient * (-1)^m',
            'polynomial_encoding': 'bit vectors, constant coefficient first', 'summary': summaries,
            'curves': records}


def verify_affine_counts(records):
    fields = (2, 4, 8, 16, 32, 64, 128)
    for q in fields:
        field = Field(q)
        parity = -1 if field.degree % 2 else 1
        powers = [[1] for _ in range(q)]
        for a in range(q):
            for _ in range(4):
                powers[a].append(field.mul[powers[a][-1]][a])
        for row in records:
            affine = 0
            for a in range(q):
                for b in range(q):
                    value = 0
                    for i, j in row['equation']:
                        value ^= field.mul[powers[a][i]][powers[b][j]]
                    affine += not value
            c, d = row['affine_count']
            assert affine == q + c + d * parity, (q, row['chart'], row['index'], affine, c, d)
    return fields


if __name__ == '__main__':
    report = census()
    report['verified_fields'] = verify_affine_counts(report['curves'])
    print(json.dumps(report, separators=(',', ':')))

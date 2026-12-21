"""Closed raw distribution of seven-point concurrence counts over binary fields."""

import argparse
import json
from collections import Counter
from fractions import Fraction
from math import comb

from conic_binary_divisor_intersections import correction_tables


MARKS = {"same_cycle": 12, "different_shared": 4,
         "different_four_cycle": 8, "different_long_path": 2}


def frobenius_trace(m, numerator):
    """Power sum of reciprocal roots of a numerator, by Newton's identities."""
    degree = len(numerator) - 1
    traces = [degree]
    for k in range(1, m + 1):
        bound = min(degree, k - 1)
        value = -sum(numerator[j] * traces[k - j] for j in range(1, bound + 1))
        if k <= degree:
            value -= k * numerator[k]
        traces.append(value)
    return traces[m]


def divisor_totals(m):
    q = 2**m
    i2, i3 = int(m % 2 == 0), int(m % 3 == 0)
    t2 = frobenius_trace(m, (1, 2, 2))
    t1 = frobenius_trace(m, (1, 1, 2))
    u = frobenius_trace(m, (1, 3, 5, 6, 4))
    return divisor_formula(q, q*i2, i2, i3, t2, t1, u)


def divisor_formula(q, qi2, i2, i3, t2, t1, u):
    sign = 2 * i2 - 1
    return {
        "same_cycle": (3, 7*q - 1 + 2*qi2, {
            4: 36*q - 18 - 12*i2 - 18*i3,
            9: 6*q - 3,
        }),
        "different_shared": (2, 7*q - 2, {
            3: 25*q + 6*qi2 - 22 - 18*i2 - 6*i3 - 6*t2,
            4: 4*q - 2 - 6*i2,
            5: 4*q - 3 - 4*i2,
            9: 4*q - 4 - 2*sign,
        }),
        "different_four_cycle": (7, 6*q, {
            9: 28*q - 16 - 16*sign,
        }),
        "different_long_path": (2, 8*q + 1 - 2*i2, {
            3: 30*q + 4*qi2 - 2 - 36*i2 - 12*i3 - 6*t2 - 3*t1 - 2*u,
            4: 4*q + 1 - 6*i2 - 6*i3,
            5: 5*q - 1 - 4*i2 - 2*t2,
            9: 2*q - sign,
        }),
    }


def exact_chart_totals(m):
    q = 2**m
    result = {}
    corrections = correction_tables()
    for name, (generic, forbidden, allowed) in divisor_totals(m).items():
        counts = Counter(allowed)
        counts[generic] += q*q - forbidden - sum(allowed.values())
        for k, row in corrections[name]["corrections"].items():
            counts[k] += sum(value for degree, value in row.items() if m % degree == 0)
        assert min(counts.values()) >= 0, (m, name, counts)
        result[name] = {k: v for k, v in counts.items() if v}
    return result


def raw_binary_seven(m):
    if m < 3:
        raise ValueError("use a binary field of size at least eight")
    q = 2**m
    group = q * (q*q - 1)
    pairs = Counter()
    for name, counts in exact_chart_totals(m).items():
        for k, size in counts.items():
            pairs[k] += Fraction(group * size, MARKS[name])
    raw = {}
    for k, size in pairs.items():
        value = size / comb(k, 2)
        assert value.denominator == 1
        raw[k] = int(value)
    first = (q*q - 1) * comb(q // 2, 3) * (q - 5)
    raw[1] = first - sum(k * v for k, v in raw.items())
    raw[0] = comb(q + 1, 7) - sum(raw.values())
    assert min(raw.values()) >= 0
    return dict(sorted((k, v) for k, v in raw.items() if v))


def verify(max_degree=9):
    from conic_binary_five_exact import five_center_count
    from conic_profile_root_census import chart_census, chart_equations, finite_field
    from shared_edge_modular import Poly
    from two_matching_generic import charts

    fields = [2**m for m in range(3, max_degree + 1)]
    for m in range(3, max_degree + 1):
        q = 2**m
        field, elements = finite_field(q)
        params = tuple(elements)
        ring = Poly(field)
        expected = exact_chart_totals(m)
        for name, (brackets, tests) in zip(charts(), chart_equations()):
            actual = Counter()
            for profile, count in chart_census(ring, params, brackets, tests).items():
                actual[sum(profile)] += count
            assert actual == expected.get(name, {}), (q, name, actual, expected.get(name, {}))
        assert raw_binary_seven(m).get(5, 0) == five_center_count(m)
    assert raw_binary_seven(4) == {5: 408, 7: 12240, 9: 2720, 11: 4080}
    return {"ok": True, "fields": fields, "q32_five": raw_binary_seven(5)[5],
            "q64_nine": raw_binary_seven(6)[9]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int)
    parser.add_argument("--max-check-degree", type=int, default=9)
    args = parser.parse_args()
    if args.degree is None:
        result = verify(args.max_check_degree)
    else:
        result = {"ok": True, "field": 2**args.degree, "counts": raw_binary_seven(args.degree)}
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

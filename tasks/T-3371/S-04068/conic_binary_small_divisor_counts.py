"""Exact affine counts for binary total-four and forbidden divisors."""

import argparse
from functools import reduce
import json
from math import comb
from operator import xor
from conic_binary_divisors import load_catalogue
from typing import NamedTuple


class Count(NamedTuple):
    q: int = 0
    q_even: int = 0
    q_third: int = 0
    constant: int = 0
    even: int = 0
    third: int = 0

    def at(self, degree):
        even, third = degree % 2 == 0, degree % 3 == 0
        return (
            (1 << degree) * (self.q + self.q_even * even + self.q_third * third)
            + self.constant + self.even * even + self.third * third
        )


def total(counts):
    return Count(*(sum(column) for column in zip(*counts))) if counts else Count()


def mul(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        left <<= 1
        right >>= 1
    return result


def remainder(polynomial, modulus):
    while polynomial.bit_length() >= modulus.bit_length():
        polynomial ^= modulus << (polynomial.bit_length() - modulus.bit_length())
    return polynomial


def gcd(left, right):
    while right:
        left, right = right, remainder(left, right)
    return left


def roots(polynomial):
    """Coefficients of 1, [2|m], [3|m] for a nonzero polynomial of degree at most 3."""
    assert 0 < polynomial < 16
    return (
        sum(remainder(polynomial, f) == 0 for f in (2, 3)),
        2 * (remainder(polynomial, 7) == 0),
        3 * sum(remainder(polynomial, f) == 0 for f in (11, 13)),
    )


def coordinate_polynomial(terms, axis):
    return sum(1 << exponent[axis] for exponent in terms)


def linear_count(terms):
    dx, dy = (max(e[axis] for e in terms) for axis in (0, 1))
    if not dx or not dy:
        degree_coefficients = roots(coordinate_polynomial(terms, int(not dx)))
        return Count(*degree_coefficients)
    if dy != 1:
        if dx != 1:
            return None
        terms = {(j, i) for i, j in terms}
    coefficient = sum(1 << i for i, j in terms if j)
    constant = sum(1 << i for i, j in terms if not j)
    assert gcd(coefficient, constant) == 1
    r0, r2, r3 = roots(coefficient)
    return Count(q=1, constant=-r0, even=-r2, third=-r3)


def transformed(terms, exponent_map):
    result = set()
    for i, j in terms:
        new = exponent_map(i, j)
        assert min(new) >= 0
        result.symmetric_difference_update((new,))
    return result


def translate(terms, shift_x, shift_y):
    result = set()
    for i, j in terms:
        xs = range(i + 1) if shift_x else (i,)
        ys = range(j + 1) if shift_y else (j,)
        result.symmetric_difference_update((a, b) for a in xs for b in ys
                                           if comb(i, a) * comb(j, b) % 2)
    return result


def artin_schreier_identity(numerator, denominator, base_n, base_d, shift_n, shift_d):
    """Check n/d = base_n/base_d + (shift_n/shift_d)^2 + shift_n/shift_d."""
    shift_sq_d = mul(shift_d, shift_d)
    correction = mul(shift_n, shift_n) ^ mul(shift_n, shift_d)
    assert mul(numerator, mul(base_d, shift_sq_d)) == mul(
        denominator, mul(base_n, shift_sq_d) ^ mul(base_d, correction),
    )


def nonlinear_count(chart, index, excluded, terms):
    if chart == "different_shared" and not excluded:
        if index == 8:
            # z=xy, with y nonzero, reduces the equation to y=1+z+z^2.
            assert transformed(terms, lambda i, j: (i, j - i)) == {
                (0, 0), (0, 1), (1, 0), (2, 0),
            }
            return Count(q=1, even=-2)
        assert index == 20
        # z=xy with x,z nonzero gives xz=1+z+z^2.
        assert transformed(terms, lambda i, j: (i - j, j)) == {
            (0, 0), (0, 1), (0, 2), (1, 1),
        }
        return Count(q=1, constant=-1, even=-2)

    assert chart == "different_long_path"
    if excluded:
        assert index == 6
        # v=y+1, x=u*v gives u^2+u=(v+1)^3/v^2 when v is nonzero.
        shifted = translate(terms, False, True)
        assert {i for i, j in shifted if not j} == {0, 2}
        assert transformed(shifted, lambda i, j: (i, i + j)) == {
            (0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (2, 2),
        }
        artin_schreier_identity(15, 4, 3, 1, 1, 2)
        return Count(q=1, constant=1, even=-2)

    if index == 21:
        # When y is nonzero, x=u*y gives uy=u^2+u+1.
        assert {i for i, j in terms if not j} == {2}
        assert transformed(terms, lambda i, j: (i, i + j - 2)) == {
            (0, 0), (1, 0), (1, 1), (2, 0),
        }
        return Count(q=1, even=-2)

    assert index in (31, 41)
    # Shift to (1,1), and write B=t*A outside the line A=0.
    shifted = translate(terms, True, True)
    on_axis = {j for i, j in shifted if not i}
    off_axis = transformed(shifted, lambda i, j: (i + j - 3, j))
    if index == 31:
        assert on_axis == {3}
        assert off_axis == {(0, 0), (0, 1), (0, 3), (1, 2)}
        return Count(q=1, third=-3)
    assert on_axis == {3, 4}
    assert off_axis == {(0, 0), (0, 2), (0, 3), (1, 2), (1, 4), (2, 3)}
    # Away from t=0,1, set u=t^3*A/(t^4+t^2). The right side
    # is 1/t plus the Artin--Schreier coboundary of t/(t+1)^2.
    artin_schreier_identity(13, mul(2, mul(5, 5)), 1, 2, 2, 5)
    return Count(q=1, constant=1, even=-2, third=-3)


def curve_counts(data=None):
    if data is None:
        data = load_catalogue()
    result = {}
    for name, chart in data["charts"].items():
        if chart is None:
            continue
        result[name] = {"four": {}, "excluded": {}}
        for kind, rows in (("four", chart["curves"]), ("excluded", chart["excluded"])):
            for index, row in enumerate(rows):
                if kind == "four" and sum(row["profile"]) != 4:
                    continue
                terms = set(map(tuple, row["equation"]))
                count = linear_count(terms)
                if count is None:
                    count = nonlinear_count(name, index, kind == "excluded", terms)
                result[name][kind][index] = count
    return result


def verify_totals(result):
    expected = {
        "same_cycle": (Count(36, constant=-18, even=-12, third=-18),
                       Count(7, q_even=2, constant=-1)),
        "different_shared": (Count(4, constant=-2, even=-6), Count(7, constant=-2)),
        "different_four_cycle": (Count(), Count(6)),
        "different_long_path": (Count(4, constant=1, even=-6, third=-6),
                                Count(8, constant=1, even=-2)),
    }
    for chart, (four, excluded) in expected.items():
        assert total(list(result[chart]["four"].values())) == four
        assert total(list(result[chart]["excluded"].values())) == excluded


def irreducible_modulus(degree):
    x = 2
    for candidate in range((1 << degree) + 1, 1 << (degree + 1), 2):
        current = x
        for _ in range(degree // 2):
            current = remainder(mul(current, current), candidate)
            if gcd(current ^ x, candidate) != 1:
                break
        else:
            return candidate
    raise AssertionError("no irreducible binary polynomial of the requested degree")


def check_field(data, result, degree):
    q = 1 << degree
    even = int(degree % 2 == 0)
    modulus = irreducible_modulus(degree)
    products = [[remainder(mul(a, b), modulus) for b in range(q)] for a in range(q)]
    powers = [[1] * q, list(range(q))]
    for _ in range(3):
        powers.append([products[x][p] for x, p in enumerate(powers[-1])])
    valid_chart_sizes = {
        "same_cycle": (q - 2 - 2 * even) * (q - 5),
        "different_shared": (q - 2) * (q - 5) + 2 * even,
        "different_four_cycle": (q - 2) * (q - 4),
        "different_long_path": (q - 2) * (q - 6) + 4 * even,
    }
    for name, chart in result.items():
        excluded_union = set()
        for kind, counts in chart.items():
            rows = data["charts"][name]["curves" if kind == "four" else "excluded"]
            for index, count in counts.items():
                terms = rows[index]["equation"]
                zeros = {
                    (x, y) for x in range(q) for y in range(q)
                    if reduce(xor, (products[powers[i][x]][powers[j][y]] for i, j in terms), 0) == 0
                }
                assert len(zeros) == count.at(degree), (degree, name, kind, index, len(zeros))
                if kind == "excluded":
                    excluded_union.update(zeros)
        assert q * q - len(excluded_union) == valid_chart_sizes[name]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, help="evaluate the formulas at this binary field degree")
    parser.add_argument("--check-through", type=int, default=6, help="independently enumerate fields through this degree")
    args = parser.parse_args()
    if args.degree is not None and args.degree < 1:
        parser.error("--degree must be positive")
    data = load_catalogue()
    result = curve_counts(data)
    verify_totals(result)
    for degree in range(1, args.check_through + 1):
        check_field(data, result, degree)
    convert = (lambda count: count.at(args.degree)) if args.degree else Count._asdict
    output = {
        chart: {kind: {"sum": convert(total(list(counts.values()))),
                       "rows": {index: convert(count) for index, count in counts.items()}}
                for kind, counts in kinds.items()}
        for chart, kinds in result.items()
    }
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()

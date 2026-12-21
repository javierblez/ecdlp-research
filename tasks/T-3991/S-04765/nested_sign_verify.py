"""Exact polynomial and subset-census checks for nested energy sign laws."""

from fractions import Fraction
from itertools import product
from math import comb, factorial
import json

from check_nested_covariance import FIELDS, census, predicted_covariance
from check_m2_sign import PRIMES, closed_covariance


def poly(*coefficients):
    values = tuple(Fraction(value) for value in coefficients)
    while len(values) > 1 and not values[-1]:
        values = values[:-1]
    return values


def add(x, y):
    return poly(*(sum((x[i] if i < len(x) else 0,
                       y[i] if i < len(y) else 0))
                  for i in range(max(len(x), len(y)))))


def neg(x):
    return poly(*(-value for value in x))


def sub(x, y):
    return add(x, neg(y))


def mul(x, y):
    values = [Fraction(0)] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            values[i + j] += a * b
    return poly(*values)


def scale(x, value):
    return poly(*(value * entry for entry in x))


def product_poly(*factors):
    result = poly(1)
    for factor in factors:
        result = mul(result, factor)
    return result


def gram_polynomials():
    r = poly(1, 2)
    rm = lambda value: sub(r, poly(value))
    r2 = mul(r, r)
    r3 = mul(r2, r)
    return {
        (2, 2, 2): scale(rm(1), 32),
        (2, 3, 2): scale(rm(1), 384),
        (2, 4, 2): scale(product_poly(rm(1), rm(8)), 192),
        (3, 3, 2): mul(rm(1), sub(scale(r, 2592), poly(16704))),
        (3, 4, 2): scale(mul(rm(1), add(sub(r2, scale(r, 14)), poly(51))), 864),
        (4, 4, 2): scale(mul(rm(1), sub(add(sub(r3, scale(r2, 21)),
                                                scale(r, 151)), poly(379))), 288),
        (3, 3, 3): scale(mul(rm(1), rm(1)), 144),
        (3, 4, 3): scale(product_poly(rm(1), rm(7)), 864),
        (4, 4, 3): scale(product_poly(rm(1), rm(7), rm(8)), 768),
        (4, 4, 4): scale(product_poly(rm(1), rm(5), rm(7)), 48),
    }


def binomial_h(j):
    return scale(product_poly(*(poly(-i, 1) for i in range(j))),
                 Fraction(1, factorial(j)))


def centered_numerator(k, l, j, grams, totals):
    key = (min(k, l), max(k, l), j)
    denominator = binomial_h(j)
    correction = scale(mul(totals[k], totals[l]), comb(k, j) * comb(l, j))
    numerator = sub(mul(grams[key], denominator), correction)
    return numerator, denominator


def check_symbolic():
    h = poly(0, 1)
    r = poly(1, 2)
    rm = lambda value: sub(r, poly(value))
    totals = {
        2: scale(rm(1), 4),
        3: scale(product_poly(rm(1), rm(5)), 6),
        4: product_poly(rm(1), rm(5), rm(7)),
    }
    grams = gram_polynomials()
    expected = {
        (2, 2, 2): Fraction(64),
        (2, 3, 2): Fraction(-384),
        (2, 4, 2): Fraction(384),
        (3, 3, 3): Fraction(576),
        (3, 4, 3): Fraction(-1152),
        (4, 4, 4): Fraction(384),
    }
    leading_checked = 0
    for k, l in product((2, 3, 4), repeat=2):
        for j in range(2, min(k, l) + 1):
            numerator, denominator = centered_numerator(k, l, j, grams, totals)
            gap = len(numerator) - len(denominator)
            assert gap <= k - 1, (k, l, j, gap)
            leading = (numerator[-1] / denominator[-1]
                       if gap == k - 1 else Fraction(0))
            assert leading == expected.get((k, l, j), Fraction(0)), (k, l, j, leading)
            leading_checked += 1
    exact_pair = {
        (2, 2, 2): scale(product_poly(h, sub(h, poly(3))), 64),
        (2, 3, 2): scale(product_poly(h, sub(h, poly(4))), -384),
        (2, 4, 2): scale(product_poly(h, sub(h, poly(5))), 384),
    }
    for key, rhs_numerator in exact_pair.items():
        numerator, denominator = centered_numerator(*key, grams, totals)
        assert sub(mul(numerator, sub(h, poly(1))),
                   mul(rhs_numerator, denominator)) == poly(0), key
    return leading_checked, len(exact_pair)


def main():
    leading_checked, exact_pair_checked = check_symbolic()
    nested_cells = 0
    nested_pairs = 0
    for r in FIELDS:
        cells, pairs = census(r)
        nested_cells += cells
        nested_pairs += pairs
    m2_cells = 0
    for r in PRIMES:
        h = (r - 1) // 2
        for n in range(2, h + 1):
            assert closed_covariance(r, n) == predicted_covariance(r, 2, n)
            m2_cells += 1
    extra_zeros = [(m, r, n) for m in (3, 4) for r in PRIMES
                   for n in range(m, (r - 1) // 2 - 1)
                   if predicted_covariance(r, m, n) == 0]
    assert extra_zeros == [(3, 19, 5)]
    assert (leading_checked, exact_pair_checked) == (14, 3)
    assert (nested_cells, nested_pairs, m2_cells) == (288, 4968036, 464)
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "leading_cells": leading_checked,
        "exact_pair_entries": exact_pair_checked,
        "nested_fields": len(FIELDS),
        "nested_cells": nested_cells,
        "nested_pairs": nested_pairs,
        "m2_cells": m2_cells,
        "extra_zeros_m3_m4": len(extra_zeros),
        "r19_m3_n6": str(predicted_covariance(19, 3, 6)),
    }, sort_keys=True))


if __name__ == "__main__":
    main()

"""Check the closed quadratic sign law for nested energy covariance with m=2."""

from fractions import Fraction
import json

from check_nested_covariance import falling, predicted_covariance


PRIMES = (11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 59, 73, 101, 127, 149, 199)


def quadratic(h, n):
    t = n - 2
    return 6 * t * t - 6 * (h - 3) * t + (h - 3) * (h - 4)


def closed_covariance(r, n):
    h = (r - 1) // 2
    return Fraction(128 * h * (h - n) * (h - n - 1) * quadratic(h, n),
                    (h - 1) * falling(h, 5))


def main():
    cells = 0
    negative = 0
    zero = 0
    positive = 0
    for r in PRIMES:
        h = (r - 1) // 2
        for n in range(2, h + 1):
            value = closed_covariance(r, n)
            assert value == predicted_covariance(r, 2, n), (r, n, value)
            cells += 1
            negative += value < 0
            zero += value == 0
            positive += value > 0
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "primes": len(PRIMES),
        "cells": cells,
        "positive": positive,
        "negative": negative,
        "zero": zero,
        "r11_m2_n3": str(closed_covariance(11, 3)),
        "r19_m2_n3": str(closed_covariance(19, 3)),
    }, sort_keys=True))


if __name__ == "__main__":
    main()

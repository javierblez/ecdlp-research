"""Check the beta inversion and compare finite conic tails with Poisson tails."""

import argparse
import json
from fractions import Fraction
from math import comb, exp, lgamma, log

from conic_general_center_moments import fixed_one, involution_fixed_points, moment_totals, prime_characteristic


def poisson_tail(mean, r):
    """Sum the tail in units of its first term."""
    relative = term = 1.0
    j = r
    while True:
        j += 1
        term *= mean/j
        if relative + term == relative:
            break
        relative += term
    return exp(-mean+r*log(mean)-lgamma(r+1)+log(relative))


def beta_checks():
    cases = 0
    for k in range(1, 33):
        for r in range(1, k+1):
            exact = comb(k, r) * sum(Fraction((-1)**d * r * comb(k-r, d), r+d)
                                     for d in range(k-r+1))
            assert exact == 1
            cases += 1
    return cases


def choose_threshold(q, n):
    mean = n*n/(2*(q+1))
    r = 1
    while q*q*poisson_tail(mean, r+1) >= (mean/(r+2))**0.5:
        r += 1
    return mean, r


def corrected_tail(mean, r, n, population, leading):
    def mass(k):
        return exp(-mean+k*log(mean)-lgamma(k+1)) if k >= 0 else 0.0

    def derivative(j):
        return sum((-1)**d * comb(j-1, d) * mass(r-j+d) for d in range(j))

    first = leading - (mean*derivative(1) + 2*mean**2*derivative(2))/n
    second = first + mean**2*derivative(2)/population
    second += (5.5*mean**2*derivative(2) + (26/3)*mean**3*derivative(3)
               + 2*mean**4*derivative(4))/(n*n)
    return first, second


def binary_tail(q, n, r):
    """Exact center tail by a recurrence in the completed-pair count."""
    chords = q//2
    total = 0
    for fixed_selected in (0, 1):
        active = n-fixed_selected
        completed = max(r, active-chords)
        singles = active-2*completed
        if not 0 <= singles <= chords-completed:
            continue
        weight = comb(chords, completed)*comb(chords-completed, singles)*2**singles
        while True:
            total += weight
            if singles < 2:
                break
            denominator = 4*(completed+1)*(chords-completed-singles+1)
            weight, residue = divmod(weight*singles*(singles-1), denominator)
            assert residue == 0
            singles -= 2
            completed += 1
    return total


def run(full=False):
    single = []
    for q, n in ((256, 32), (4096, 128), (65536, 640), (1048576, 3072)):
        lam, r = choose_threshold(q, n)
        integer = binary_tail(q, n, r)
        if q <= 4096:
            assert integer == fixed_one(q, n, r, 1)
        exact = Fraction(integer, comb(q+1, n))
        approximate = poisson_tail(lam, r)
        first, second = corrected_tail(lam, r, n, q+1, approximate)
        single.append({"q": q, "n": n, "r": r, "lambda": lam,
                       "exact_over_poisson_tail": float(exact)/approximate,
                       "first_correction_over_poisson_tail": first/approximate,
                       "second_correction_over_poisson_tail": second/approximate})

    double = []
    fields = [(127, 17), (256, 24)]
    if full:
        fields.append((509, 32))
    for q, n in fields:
        lam, r = choose_threshold(q, n)
        supports, once, _, pairs = moment_totals(q, (n,), r)[n]
        centers = sum(involution_fixed_points(q, prime_characteristic(q)).values())
        exact_one = Fraction(once, supports*centers)
        exact_joint = Fraction(pairs, supports*centers*(centers-1))
        approximate = poisson_tail(lam, r)
        double.append({"q": q, "n": n, "r": r, "lambda": lam,
                       "factorial_second_over_poisson_formula": float(exact_joint)/approximate**2,
                       "factorial_second_over_exact_one_square": float(exact_joint/exact_one**2)})
    return {"ok": True, "beta_inversions": beta_checks(), "single": single, "ordered_pairs": double}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include the larger ordered-pair calculations")
    args = parser.parse_args()
    print(json.dumps(run(args.full), sort_keys=True))

"""Verify the collision generating function and finite-size extreme scales."""

import json
from fractions import Fraction
from itertools import combinations, product
from math import comb, exp, log, pi, prod, sqrt

from conic_moderate_maximum_check import binary_tail, poisson_tail
from conic_moment_direct_oracle import PlaneChordOracle


def sizes_for_mask(mask, matchings):
    return tuple(sum(mask & edge == edge for edge in chords) for chords in matchings)


def direct_bernoulli(size, matchings, density, values):
    return sum(density**mask.bit_count() * (1-density)**(size-mask.bit_count())
               * prod(z**count for z, count in zip(values, sizes_for_mask(mask, matchings)))
               for mask in range(1 << size))


def collision_expansion(size, matchings, density, values):
    edges = [(mask, density**2*(z-1)) for z, chords in zip(values, matchings) for mask in chords]
    normalized = [a/(1+a) for _, a in edges]
    factors = []
    for label in range(size):
        incident = [i for i, (mask, _) in enumerate(edges) if (mask >> label) & 1]
        options = [((), Fraction(1))]
        for width in range(2, len(incident)+1):
            c = density*(1/density-1)**width + (1-density)*(-1)**width
            options.extend((subset, c) for subset in combinations(incident, width))
        factors.append(options)
    remainder = Fraction()
    for selected in product(*factors):
        required = set().union(*(set(indices) for indices, _ in selected))
        remainder += prod(c for _, c in selected) * prod(normalized[i] for i in required)
    return prod(1+a for _, a in edges) * remainder


def insert_size_variable(size, matchings, density, values, u):
    return sum((density*u)**mask.bit_count() * (1-density)**(size-mask.bit_count())
               * prod(z**count for z, count in zip(values, sizes_for_mask(mask, matchings)))
               for mask in range(1 << size))


def collision_checks():
    cases = 0
    conditional_cases = 0
    for q in (5, 7, 8, 9):
        oracle = PlaneChordOracle(q)
        centers = [chords for chords in oracle.center_chords if chords]
        left, right = next((a, b) for a, b in combinations(centers, 2) if set(a) & set(b))
        other = next(c for c in centers if c != left and not(set(c) & set(left)))
        selected = [(left, right), (left, other)]
        if q <= 7:
            selected.append((left, right, other))
        for matchings in selected:
            for density in (Fraction(1, 5), Fraction(2, 5)):
                for values in ((Fraction(3, 2), Fraction(-1, 2), Fraction(5, 4)),
                               (Fraction(1, 2), Fraction(7, 4), Fraction(3, 2))):
                    values = values[:len(matchings)]
                    direct = direct_bernoulli(q+1, matchings, density, values)
                    assert direct == collision_expansion(q+1, matchings, density, values)
                    cases += 1
                    for u in (Fraction(1, 2), Fraction(3, 2)):
                        factor = 1-density+density*u
                        relabeled = direct_bernoulli(q+1, matchings, density*u/factor, values)
                        assert factor**(q+1)*relabeled == insert_size_variable(q+1, matchings, density, values, u)
                        conditional_cases += 1
    return cases, conditional_cases


def saddle(count, mean):
    def equation(x):
        return x*log(x/mean)-x+mean+0.5*log(2*pi*x)+log(1-mean/x)-log(count)

    lo, hi = mean*(1+1e-10), 2*mean+20
    while equation(hi) < 0:
        hi *= 2
    for _ in range(80):
        mid = (lo+hi)/2
        if equation(mid) < 0:
            lo = mid
        else:
            hi = mid
    center = (lo+hi)/2
    return center, 1/log(center/mean)


def finite_tails():
    rows = []
    for q, nominal_mean in ((2**16, log(2**16)), (2**19, 2*log(2**19)), (2**22, 32.0)):
        n = round(sqrt(2*(q+1)*nominal_mean))
        mean = n*n/(2*(q+1))
        center, width = saddle(q*q-1, mean)
        r = round(center)
        exact = Fraction(binary_tail(q, n, r), comb(q+1, n))
        poisson = poisson_tail(mean, r)
        rows.append({"q": q, "n": n, "r": r, "mean": mean, "a": center, "b": width,
                     "exact_over_poisson": float(exact)/poisson,
                     "poisson_intensity": (q*q-1)*poisson,
                     "saddle_intensity": exp(-(r-center)/width)})
    return rows


if __name__ == "__main__":
    collision_cases, conditioning_cases = collision_checks()
    print(json.dumps({"ok": True, "collision_cases": collision_cases,
                      "conditioning_cases": conditioning_cases, "finite_tails": finite_tails()}, sort_keys=True))

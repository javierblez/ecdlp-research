"""Symbolic line arrangement behind triple support multiplicities."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import gcd
import json


ZERO = (0, 0, 0)
ONE = (1, 0, 0)
U = (0, 1, 0)
V = (0, 0, 1)


def scale(a, k):
    return tuple(k * x for x in a)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def sub(a, b):
    return add(a, scale(b, -1))


def normalized_line(form):
    if form[1] == form[2] == 0:
        return None
    divisor = gcd(gcd(abs(form[0]), abs(form[1])), abs(form[2]))
    values = tuple(x // divisor for x in form)
    if next(x for x in values if x) < 0:
        values = tuple(-x for x in values)
    return values


def relevant_lines():
    lines = set()
    domain = (U, V, sub(U, ONE), add(U, ONE), sub(V, ONE), add(V, ONE), sub(V, U), add(V, U))
    candidates = tuple(add(ONE, add(scale(U, s), scale(V, t))) for s, t in product((-1, 1), repeat=2))
    forms = list(domain)
    for candidate in candidates:
        for target in (ZERO, ONE, U, V):
            for sign in ((1,) if target == ZERO else (-1, 1)):
                forms.append(sub(candidate, scale(target, sign)))
    for x, y in combinations(candidates, 2):
        forms.extend((sub(x, y), add(x, y)))
    for repeated, others in ((ONE, (U, V)), (U, (ONE, V)), (V, (ONE, U))):
        for s, t in product((-1, 1), repeat=2):
            forms.append(add(scale(repeated, 2), add(scale(others[0], s), scale(others[1], t))))
    for form in forms:
        line = normalized_line(form)
        if line is not None:
            lines.add(line)
    return tuple(sorted(lines))


def evaluate(form, u, v):
    return form[0] + form[1] * u + form[2] * v


def orbit(value):
    return min(value, -value)


def classification(u, v):
    if u in (0, 1, -1) or v in (0, 1, -1, u, -u):
        return None
    bases = (Fraction(1), u, v)
    fourth = set()
    for s, t in product((-1, 1), repeat=2):
        q = 1 + s * u + t * v
        if q and orbit(q) not in {orbit(x) for x in bases}:
            fourth.add(orbit(q))
    relations = 0
    for i in range(3):
        a = bases[i]
        b, c = (bases[j] for j in range(3) if j != i)
        for s, t in product((-1, 1), repeat=2):
            relations += 2 * a + s * b + t * c == 0
    return (24 * relations, 48 * len(fourth))


def intersection(x, y):
    c1, a1, b1 = x
    c2, a2, b2 = y
    det = a1 * b2 - a2 * b1
    if det == 0:
        return None
    return (Fraction(b1 * c2 - b2 * c1, det), Fraction(a2 * c1 - a1 * c2, det))


def prime_factors(value):
    value = abs(value)
    result = set()
    divisor = 2
    while divisor * divisor <= value:
        if value % divisor == 0:
            result.add(divisor)
            while value % divisor == 0:
                value //= divisor
        divisor += 1
    if value > 1:
        result.add(value)
    return result


def determinant3(x, y, z):
    return (x[0] * (y[1] * z[2] - y[2] * z[1])
            - x[1] * (y[0] * z[2] - y[2] * z[0])
            + x[2] * (y[0] * z[1] - y[1] * z[0]))


def certificate():
    lines = relevant_lines()
    exceptional_primes = set()
    for x, y in combinations(lines, 2):
        exceptional_primes.update(prime_factors(x[1] * y[2] - y[1] * x[2]))
        for i, j in ((0, 1), (0, 2), (1, 2)):
            exceptional_primes.update(prime_factors(x[i] * y[j] - y[i] * x[j]))
    for x, y, z in combinations(lines, 3):
        exceptional_primes.update(prime_factors(determinant3(x, y, z)))
    intersections = set()
    on_line = defaultdict(set)
    for x, y in combinations(lines, 2):
        point = intersection(x, y)
        if point is None:
            continue
        intersections.add(point)
        on_line[x].add(point)
        on_line[y].add(point)
    generic_line_types = Counter()
    line_intersection_counts = defaultdict(Counter)
    for line in lines:
        c, a, b = line
        for t in range(1000):
            u, v = (Fraction(t), Fraction((-c-a*t), b)) if b else (Fraction(-c, a), Fraction(t))
            if all(evaluate(other, u, v) != 0 for other in lines if other != line):
                kind = classification(u, v)
                generic_line_types[kind] += 1
                line_intersection_counts[str(kind)][len(on_line[line])] += 1
                break
        else:
            raise AssertionError((line, "no generic point"))
    point_types = Counter(classification(*point) for point in intersections)
    off_line = None
    for u, v in product(range(50, 80), repeat=2):
        if all(evaluate(line, Fraction(u), Fraction(v)) != 0 for line in lines):
            off_line = classification(Fraction(u), Fraction(v))
            break
    return {
        "ok": True,
        "lines": len(lines),
        "possible_exceptional_primes": sorted(exceptional_primes),
        "intersections": len(intersections),
        "generic_line_types": {str(k): v for k, v in generic_line_types.items()},
        "line_intersection_counts": {key: dict(value) for key, value in line_intersection_counts.items()},
        "intersection_types": {str(k): v for k, v in point_types.items()},
        "off_line_type": str(off_line),
    }


def main():
    print(json.dumps(certificate(), sort_keys=True))


if __name__ == "__main__":
    main()

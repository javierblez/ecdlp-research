"""Compare the square certificate with ordinary doubling on smooth split cubics."""
import json
from collections import Counter
from itertools import combinations


def double(point, linear_coefficient, prime):
    if point is None or point[1] == 0:
        return None
    x, y = point
    slope = (3 * x * x + linear_coefficient) * pow(2 * y, -1, prime) % prime
    x2 = (slope * slope - 2 * x) % prime
    return x2, (slope * (x - x2) - y) % prime


def compare(prime, roots):
    first, second, third = roots
    a = (first * second + second * third + third * first) % prime
    b = -first * second * third % prime
    assert (4 * a**3 + 27 * b**2) % prime
    points = [None] + [(x, y) for x in range(prime) for y in range(prime)
                       if (y*y - x**3 - a*x - b) % prime == 0]
    doubles = {point: double(point, a, prime) for point in points}
    rational_two = {point for point, image in doubles.items() if image is None}
    assert rational_two == {None, *((r, 0) for r in roots)}
    count_halvable = 0
    for root in roots:
        j, k = (other for other in roots if other != root)
        d, e = (root-j) % prime, (root-k) % prime
        u_roots = [u for u in range(prime) if u*u % prime == d]
        v_roots = [v for v in range(prime) if v*v % prime == e]
        predicted = {((root + u*v) % prime, (u*v*(u+v)) % prime)
                     for u in u_roots for v in v_roots}
        actual = {point for point, image in doubles.items() if image == (root, 0)}
        assert actual == predicted
        assert len(actual) == (4 if u_roots and v_roots else 0)
        count_halvable += bool(actual)
    rational_four = sum(doubles[image] is None for image in doubles.values())
    assert rational_four == 4 * (1 + count_halvable)
    return rational_four


def main():
    distribution = Counter()
    witnesses = {}
    for p in (5, 7, 11, 13, 17, 19):
        for roots in combinations(range(p), 3):
            if sum(roots) % p == 0:
                size = compare(p, roots)
                distribution[size] += 1
                witnesses.setdefault(size, [p, list(roots)])
    curves = sum(distribution.values())
    assert set(distribution) == {4, 8, 16}
    print(json.dumps({"ok": True, "models": curves, "checked_fibers": 3*curves,
                      "sizes": dict(sorted(distribution.items())),
                      "first_examples": dict(sorted(witnesses.items()))}))


if __name__ == "__main__":
    main()


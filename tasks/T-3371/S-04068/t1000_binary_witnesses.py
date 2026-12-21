"""Count collinear seven-center supports with a tangent in characteristic two."""

from collections import Counter
from itertools import combinations
import json


def matchings(labels):
    if not labels:
        yield ()
        return
    head, *rest = labels
    for i, partner in enumerate(rest):
        for pairs in matchings(rest[:i] + rest[i + 1 :]):
            yield ((head, partner), *pairs)


def binary_polynomial_remainder(dividend, divisor):
    while dividend.bit_length() >= divisor.bit_length():
        dividend ^= divisor << (dividend.bit_length() - divisor.bit_length())
    return dividend


class BinaryField:
    def __init__(self, polynomial):
        self.size = 1 << (polynomial.bit_length() - 1)
        degree = self.size.bit_length() - 1
        for candidate_degree in range(1, degree // 2 + 1):
            for candidate in range(1 << candidate_degree, 2 << candidate_degree):
                assert binary_polynomial_remainder(polynomial, candidate)
        self.polynomial = polynomial

    def multiply(self, left, right):
        result = 0
        while right:
            if right & 1:
                result ^= left
            right >>= 1
            left <<= 1
            if left & self.size:
                left ^= self.polynomial
        return result

    def three_spaces(self):
        for a, b, c in combinations(range(1, self.size), 3):
            span = (a, b, a ^ b, c, a ^ c, b ^ c, a ^ b ^ c)
            if len(set(span)) == 7:
                support = tuple(sorted(span))
                # The lexicographically first basis uses the smallest element,
                # the next smallest, then the smallest outside their span.
                first, second = support[:2]
                basis = first, second, next(x for x in support[2:] if x != first ^ second)
                if (a, b, c) == basis:
                    yield support

    def count_centers(self, support):
        # A center on three disjoint chords determines their endpoint matching
        # and the omitted point. Thus each zero determinant counts one center.
        total = 0
        for deletion in combinations(support, 6):
            for pairs in matchings(deletion):
                sums = [a ^ b for a, b in pairs]
                prods = [self.multiply(a, b) for a, b in pairs]
                det = 0
                for i, j in combinations(range(3), 2):
                    det ^= self.multiply(sums[i], prods[j]) ^ self.multiply(sums[j], prods[i])
                total += det == 0
        return total

    def scalar_orbits(self, supports):
        unseen = set(supports)
        orbits = []
        while unseen:
            witness = min(unseen)
            orbit = {
                tuple(sorted(self.multiply(a, x) for x in witness))
                for a in range(1, self.size)
            }
            assert orbit <= unseen
            unseen.difference_update(orbit)
            orbits.append((witness, len(orbit)))
        return orbits


if __name__ == '__main__':
    fields = [BinaryField(polynomial) for polynomial in (0b1011, 0b10011, 0b100101, 0b1000011)]
    sizes = {8: 1, 16: 15, 32: 155, 64: 1395}
    expected = {8: {21: 1}, 16: {11: 15}, 32: {9: 155}, 64: {7: 819, 9: 567, 21: 9}}
    histograms = {}
    for field in fields:
        spaces = list(field.three_spaces())
        assert len(spaces) == len(set(spaces)) == sizes[field.size]
        census = [(support, field.count_centers(support)) for support in spaces]
        histograms[field.size] = dict(Counter(count for _, count in census))
        assert histograms[field.size] == expected[field.size]
    extremizers = [support for support, count in census if count == 7]
    orbits = fields[-1].scalar_orbits(extremizers)
    assert tuple(range(1, 8)) in extremizers
    assert [size for _, size in orbits] == [63] * 13
    print(json.dumps({"ok": True, "histograms": histograms, "orbits_at_64": orbits}))

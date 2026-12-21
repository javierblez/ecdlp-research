"""Finite-field witness and overlap checks for the conic Poisson limit."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
import json
from math import comb, lcm
from random import Random

from conic_moment_direct_oracle import PlaneChordOracle


def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0


def falling(n, k):
    result = 1
    for i in range(k):
        result *= n - i
    return result


def inclusion(n_total, n_draw, size):
    return Fraction(choose(n_total - size, n_draw - size), comb(n_total, n_draw))


def check_hypergeometric(n_total):
    checks = 0
    for n in range(n_total + 1):
        probability = Fraction(n, n_total)
        for size in range(n_total + 1):
            p_size = inclusion(n_total, n, size)
            assert p_size == Fraction(falling(n, size), falling(n_total, size))
            assert p_size <= probability ** size
            if n:
                assert p_size >= probability ** size * (1 - Fraction(choose(size, 2), n))
            for added in range(n_total - size + 1):
                joint = inclusion(n_total, n, size + added)
                assert joint <= probability ** added * p_size
                if p_size:
                    condition = Fraction(choose(n_total - size - added, n - size - added),
                                         comb(n_total - size, n - size))
                    assert joint == p_size * condition
        checks += 1
    return checks


def check_uniform_coupling(r):
    k = 2 * r
    checks = 0
    for total in (4 * k, 6 * k + 1, 8 * k + 3):
        for n in range(4 * k, total + 1):
            p = inclusion(total, n, k)
            assert p * p <= Fraction(3, 2) ** k * inclusion(total, n, 2 * k)
            placements = comb(total - k, n - k)
            probabilities = 0
            for i in range(k + 1):
                # Conditional on a disjoint witness already being selected.
                count = comb(k, i) * choose(total - 2 * k, n - k - i)
                if not count:
                    continue
                probabilities += count
                survive = Fraction(choose(n - i - k, k - i), comb(n - i, k - i))
                assert 1 - survive <= Fraction(k * (k - i), n - i) <= Fraction(k * k, n - k)
            assert probabilities == placements
            checks += 1
    return checks


def analytic_witness_count(q, r):
    if q % 2 == 0:
        return (q * q - 1) * choose(q // 2, r)
    return (q * (q + 1) // 2 * choose((q - 1) // 2, r)
            + q * (q - 1) // 2 * choose((q + 1) // 2, r))


def make_witnesses(oracle, r):
    """Store each chord matching once and retain multiple centers per support."""
    matching_keys = set()
    supports = defaultdict(list)
    by_center = []
    for center, chords in enumerate(oracle.center_chords):
        rows = []
        for matching in combinations(sorted(chords), r):
            assert matching not in matching_keys  # Two different chords determine the center.
            matching_keys.add(matching)
            support = sum(matching)
            assert support.bit_count() == 2 * r
            supports[support].append(center)
            rows.append(support)
        assert len(rows) == len(set(rows))
        by_center.append(rows)
    count = sum(map(len, by_center))
    assert count == len(matching_keys) == analytic_witness_count(oracle.q, r)
    return by_center, supports


def codegree_bound(q, r, j):
    k = (q + 1) // 2
    forced = (j + 1) // 2
    return (q * q * choose(k - j, r - j)
            + choose(j, 2) * (q - 1) * choose(k - j + 1, r - j + 1)
            + 3 * choose(j, 4) * choose(k - forced, r - forced))


def codegree_data(oracle, r, supports):
    n_total = oracle.q + 1
    degrees = [0] * (1 << n_total)
    for support, centers in supports.items():
        weight = len(centers)
        current = support
        while current:
            degrees[current] += weight
            current = (current - 1) & support
    count = sum(map(len, supports.values()))
    degrees[0] = count
    width = 2 * r + 1
    maxima = [0] * width
    sums = [0] * width
    binomial_sums = [0] * width
    examples = [[] for _ in range(width)]
    best = [0] * width
    for support, degree in enumerate(degrees):
        j = support.bit_count()
        if j >= width:
            assert degree == 0
            continue
        if len(examples[j]) < 8 and degree:
            examples[j].append(support)
        if degree > maxima[j]:
            maxima[j] = degree
            best[j] = support
        sums[j] += degree
        binomial_sums[j] += comb(degree, 2)
    for j in range(width):
        assert sums[j] == choose(2 * r, j) * count
        assert maxima[j] <= codegree_bound(oracle.q, r, j)
        assert 2 * binomial_sums[j] <= max(0, maxima[j] - 1) * sums[j]
        assert 2 * binomial_sums[j] <= max(0, codegree_bound(oracle.q, r, j) - 1) * sums[j]

    # Check the per-center forced-chord formula at maximal and sampled sets.
    chord_coverages = [sum(chords) for chords in oracle.center_chords]
    rng = Random(53 * oracle.q + r)
    for j in range(1, width):
        random_sets = [sum(1 << x for x in rng.sample(range(n_total), j)) for _ in range(8)]
        for support in {*random_sets, *examples[j], best[j]}:
            if support.bit_count() != j:
                continue
            by_internal = Counter()
            actual = 0
            for coverage, chords in zip(chord_coverages, oracle.center_chords):
                if support & ~coverage:
                    continue
                b = sum((edge & support) == edge for edge in chords)
                by_internal[b] += 1
                forced = j - b
                actual += choose(len(chords) - forced, r - forced)
            assert actual == degrees[support], (oracle.q, r, support)
            assert by_internal[0] <= oracle.q ** 2
            assert by_internal[1] <= choose(j, 2) * (oracle.q - 1)
            assert sum(v for i, v in by_internal.items() if i >= 2) <= 3 * choose(j, 4)

    # Invert the overlap binomial moments to get the exact unordered pairs.
    overlaps = [0] * width
    for j in reversed(range(width)):
        overlaps[j] = binomial_sums[j] - sum(comb(k, j) * overlaps[k] for k in range(j + 1, width))
        assert overlaps[j] >= 0
    assert sum(overlaps) == comb(count, 2)
    return maxima, overlaps


def check_same_center(oracle, r, by_center, overlaps):
    direct = Counter()
    for rows in by_center:
        direct.update((a & b).bit_count() for a, b in combinations(rows, 2))
    assert all(j % 2 == 0 and j < 2 * r for j in direct)
    for a in range(r):
        actual = sum(choose(len(chords), r) * choose(r, a) * choose(len(chords) - r, r - a)
                     for chords in oracle.center_chords)
        assert actual == 2 * direct[2 * a]
        assert direct[2 * a] <= overlaps[2 * a]
    return dict(sorted(direct.items()))


def partner_permutation(chords, size):
    permutation = list(range(size))
    for edge in chords:
        first_bit = edge & -edge
        a = first_bit.bit_length() - 1
        b = (edge ^ first_bit).bit_length() - 1
        permutation[a], permutation[b] = b, a
    return permutation


def permutation_order(permutation):
    remaining = set(range(len(permutation)))
    order = 1
    while remaining:
        start = next(iter(remaining))
        current = start
        length = 0
        while current in remaining:
            remaining.remove(current)
            current = permutation[current]
            length += 1
        assert current == start
        order = lcm(order, length)
    return order


def full_component_sizes(red, blue):
    sizes = Counter()
    visited = set()
    for start in range(len(red)):
        if start in visited:
            continue
        stack = [start]
        size = 0
        closed = True
        while stack:
            x = stack.pop()
            if x in visited:
                continue
            visited.add(x)
            size += 1
            for y in (red[x], blue[x]):
                if x == y:
                    closed = False
                else:
                    stack.append(y)
        if closed:
            sizes[size] += 1
    return sizes


def check_identical_support(oracle, r, supports, overlap):
    assert overlap == sum(comb(len(centers), 2) for centers in supports.values())
    partners = [partner_permutation(chords, oracle.q + 1) for chords in oracle.center_chords]
    order_counts = Counter()
    marked_pairs = Counter()
    for support, centers in supports.items():
        for i, j in combinations(centers, 2):
            marked_pairs[i, j] += 1
    for (i, j), count in marked_pairs.items():
        red, blue = partners[i], partners[j]
        order = permutation_order([blue[z] for z in red])
        assert 2 <= order <= r
        sizes = full_component_sizes(red, blue)
        assert set(sizes) <= {2, 2 * order} and sizes[2] <= 1
        expected = 0
        for shared in range(sizes[2] + 1):
            cycles, remainder = divmod(r - shared, order)
            if not remainder:
                expected += choose(sizes[2 * order], cycles)
        assert count == expected, (oracle.q, r, i, j, count, expected)
        order_counts[order] += count
    assert sum(order_counts.values()) == overlap
    return dict(sorted(order_counts.items()))


def check_exponents(r):
    beta = Fraction(r - 2, 2 * r)
    for j in range(1, 2 * r):
        d = max(r + 2 - j, r - (j + 1) // 2)
        assert r + 2 + d + (beta - 1) * (4 * r - j) < 0
    for a in range(r):
        assert 2 + 2 * r - a + (beta - 1) * (4 * r - 2 * a) < 0
    assert 3 + r // 2 + (beta - 1) * 2 * r < 0
    assert r + 3 + (beta - 1) * (2 * r + 2) < 0


def direct_moments(oracle, thresholds):
    out = {}
    for n in range(oracle.q + 2):
        counts = {r: [0, 0, 0] for r in thresholds}
        active = [r for r in thresholds if 2 * r <= n]
        factors = {r: [comb(k, r) for k in range(r, n // 2 + 1)] for r in active}
        if active:
            for support in oracle.supports(n):
                histogram = oracle.histogram(support)
                for r in active:
                    witnesses = sum(h * w for h, w in zip(histogram[r:], factors[r]))
                    centers = sum(histogram[r:])
                    counts[r][0] += witnesses
                    counts[r][1] += witnesses * (witnesses - 1)
                    counts[r][2] += witnesses != centers
        out[n] = counts
    return out


def verify_case(oracle, r, moments):
    q, n_total = oracle.q, oracle.q + 1
    check_exponents(r)
    by_center, supports = make_witnesses(oracle, r)
    maxima, overlaps = codegree_data(oracle, r, supports)
    same = check_same_center(oracle, r, by_center, overlaps)
    coincident = check_identical_support(oracle, r, supports, overlaps[-1])
    if q <= 9:
        masks = [support for rows in by_center for support in rows]
        direct = Counter((a & b).bit_count() for a, b in combinations(masks, 2))
        assert overlaps == [direct[k] for k in range(2 * r + 1)]

    w_total = sum(map(len, by_center))
    next_total = analytic_witness_count(q, r + 1)
    for n, rows in moments.items():
        support_count = comb(n_total, n)
        first, factorial_second, mismatch = rows[r]
        assert Fraction(first, support_count) == w_total * inclusion(n_total, n, 2 * r)
        exact_pair = 2 * sum(value * inclusion(n_total, n, 4 * r - k)
                             for k, value in enumerate(overlaps) if value)
        assert Fraction(factorial_second, support_count) == exact_pair
        assert Fraction(mismatch, support_count) <= next_total * inclusion(n_total, n, 2 * r + 2)

    return {'q': q, 'r': r, 'witnesses': w_total, 'distinct_supports': len(supports),
            'support_multiplicities': dict(sorted(Counter(map(len, supports.values())).items())),
            'codegree_by_j': maxima[1:],
            'overlaps_by_j': overlaps, 'same_center_overlaps': same,
            'equal_support_overlaps_by_product_order': coincident}


def run(fields=(5, 7, 8, 9, 11, 13, 16), max_r=5):
    rows = []
    checks = 0
    coupling = {}
    moment_cases = 0
    for q in fields:
        oracle = PlaneChordOracle(q)
        thresholds = tuple(range(3, min(max_r, (q + 1) // 2) + 1))
        if not thresholds:
            raise ValueError('the field must have a conic support of at least six points')
        checks += check_hypergeometric(q + 1)
        moments = direct_moments(oracle, thresholds)
        moment_cases += len(moments) * len(thresholds)
        for r in thresholds:
            if r not in coupling:
                coupling[r] = check_uniform_coupling(r)
            rows.append(verify_case(oracle, r, moments))
    return {'ok': True, 'number_of_cases': len(rows), 'hypergeometric_draw_sizes': checks,
            'coupling_draw_sizes_by_r': coupling, 'cases': rows, 'moment_cases': moment_cases}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--field', type=int)
    parser.add_argument('--max-r', type=int, default=5)
    args = parser.parse_args()
    fields = (args.field,) if args.field else (5, 7, 8, 9, 11, 13, 16)
    print(json.dumps(run(fields, args.max_r), separators=(',', ':')))


if __name__ == '__main__':
    main()

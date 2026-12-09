#!/usr/bin/env python3
"""Verify exact permutation moments of within-batch equal-label pairs."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod


def falling(n, order):
    """Return n(n-1)...(n-order+1), with zero for insufficient n."""
    return prod(range(n - order + 1, n + 1)) if n >= order else 0


def event_probability(numerator, population_size, draws):
    denominator = falling(population_size, draws)
    if not denominator:
        assert not numerator
        return Fraction(0)
    return Fraction(numerator, denominator)


def match_probabilities(label_counts):
    population_size = sum(label_counts)
    repeat_twice = [falling(count, 2) for count in label_counts]
    same_label_four = sum(falling(count, 4) for count in label_counts)
    distinct_labels_in_two_pairs = (
        sum(repeat_twice) ** 2 - sum(value * value for value in repeat_twice)
    )
    return (
        event_probability(sum(repeat_twice), population_size, 2),
        event_probability(sum(falling(count, 3) for count in label_counts), population_size, 3),
        event_probability(same_label_four + distinct_labels_in_two_pairs, population_size, 4),
    )


def exact_assignments(label_counts):
    """Enumerate each distinct arrangement of the multiset exactly once."""
    remaining = list(label_counts)
    arrangement = [0] * sum(remaining)

    def visit(position):
        if position == len(arrangement):
            yield tuple(arrangement)
            return
        for label, count in enumerate(remaining):
            if count:
                arrangement[position] = label
                remaining[label] -= 1
                yield from visit(position + 1)
                remaining[label] += 1

    yield from visit(0)


def edges_in_batches(batch_sizes):
    edges = []
    start = 0
    for batch, size in enumerate(batch_sizes):
        for left, right in combinations(range(start, start + size), 2):
            edges.append((batch, left, right))
        start += size
    return edges


def check_fixture(label_counts, batch_sizes):
    assert sum(label_counts) == sum(batch_sizes)
    p2, p3, p22 = match_probabilities(label_counts)
    edges = edges_in_batches(batch_sizes)
    edge_pairs = list(combinations(range(len(edges)), 2))
    marginal_counts = [0] * len(edges)
    joint_counts = [0] * len(edge_pairs)
    distribution = Counter()

    for assignment in exact_assignments(label_counts):
        indicators = [assignment[left] == assignment[right] for _, left, right in edges]
        distribution[sum(indicators)] += 1
        for index, equal_label in enumerate(indicators):
            marginal_counts[index] += equal_label
        for index, (first, second) in enumerate(edge_pairs):
            joint_counts[index] += indicators[first] and indicators[second]

    assignments = sum(distribution.values())
    assert assignments == factorial(sum(label_counts)) // prod(map(factorial, label_counts))
    for value in marginal_counts:
        assert Fraction(value, assignments) == p2

    tallies = Counter()
    tallies["permutations_checked"] = assignments
    tallies["single_edge_checks"] = len(edges)
    for (first, second), both_match in zip(edge_pairs, joint_counts):
        batch, left, right = edges[first]
        other_batch, other_left, other_right = edges[second]
        if len({left, right, other_left, other_right}) == 3:
            assert batch == other_batch
            category, probability = "overlapping_pair_checks", p3
        elif batch == other_batch:
            category, probability = "same_batch_disjoint_checks", p22
        else:
            category, probability = "cross_batch_disjoint_checks", p22
        assert Fraction(both_match, assignments) == probability, (
            label_counts, batch_sizes, first, second, category,
        )
        tallies[category] += 1

    pair_counts = [comb(size, 2) for size in batch_sizes]
    total_edges = sum(pair_counts)
    overlaps = 3 * sum(comb(size, 3) for size in batch_sizes)
    within_batch_disjoints = 3 * sum(comb(size, 4) for size in batch_sizes)
    cross_batch_disjoints = sum(left * right for left, right in combinations(pair_counts, 2))
    disjoints = comb(total_edges, 2) - overlaps
    assert total_edges == len(edges)
    assert overlaps == tallies["overlapping_pair_checks"]
    assert within_batch_disjoints == tallies["same_batch_disjoint_checks"]
    assert cross_batch_disjoints == tallies["cross_batch_disjoint_checks"]
    assert disjoints == within_batch_disjoints + cross_batch_disjoints

    mean = Fraction(sum(score * count for score, count in distribution.items()), assignments)
    second_moment = Fraction(
        sum(score * score * count for score, count in distribution.items()), assignments
    )
    variance = second_moment - mean**2
    independent_variance = total_edges * (p2 - p2**2)
    predicted_variance = (
        independent_variance + 2 * overlaps * (p3 - p2**2)
        + 2 * disjoints * (p22 - p2**2)
    )
    assert mean == total_edges * p2
    assert variance == predicted_variance, (label_counts, batch_sizes)
    return tallies, distribution, variance, independent_variance


def main():
    cases = (
        ((), ()),
        ((1,), (1,)),
        ((1, 1), (2,)),
        ((2,), (1, 1)),
        ((2,), (2,)),
        ((0, 2, 1), (0, 3, 0)),
        ((3,), (3,)),
        ((2, 2), (2, 2)),
        ((2, 2), (4,)),
        ((1, 1, 1, 1), (4,)),
        ((3, 2), (3, 2)),
        ((3, 2, 1), (4, 2)),
        ((3, 2, 2), (3, 3, 1)),
        ((4, 4), (4, 4)),
        ((3, 2, 2, 1), (5, 3)),
    )
    totals = Counter()
    witness = None
    for label_counts, batch_sizes in cases:
        tallies, distribution, variance, independent_variance = check_fixture(
            label_counts, batch_sizes
        )
        totals.update(tallies)
        if label_counts == batch_sizes == (2, 2):
            witness = distribution, variance, independent_variance

    assert witness == ({0: 4, 2: 2}, Fraction(8, 9), Fraction(4, 9))
    assert all(totals[key] for key in (
        "overlapping_pair_checks", "same_batch_disjoint_checks", "cross_batch_disjoint_checks",
    ))
    print(json.dumps({
        "ok": True,
        "fixtures": len(cases),
        "witness_counts": dict(witness[0]),
        "witness_variance": str(witness[1]),
        "witness_independent_variance": str(witness[2]),
        **totals,
    }, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

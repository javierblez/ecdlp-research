"""Compare nested two-center transfer tables with direct conic incidence."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb

from conic_moment_direct_oracle import PlaneChordOracle
from conic_nested_marked_transfer import diagonal_rows, distinct_pair_rows


def direct_rows(q, early_size, late_size):
    oracle = PlaneChordOracle(q)
    centers = [tuple(edges) for edges in oracle.center_chords if edges]
    size = q + 1
    all_labels = (1 << size) - 1
    states = []
    for edges in centers:
        paired = 0
        for chord in edges:
            paired |= chord
        fixed_mask = all_labels ^ paired
        fixed = fixed_mask.bit_count()
        states.append([(fixed, sum(mask & chord == chord for chord in edges),
                        (mask & fixed_mask).bit_count()) for mask in range(1 << size)])

    distinct = Counter()
    diagonal = Counter()
    for late_labels in combinations(range(size), late_size):
        late_mask = sum(1 << label for label in late_labels)
        late_states = [row[late_mask] for row in states]
        later = Counter(late_states)
        for early_labels in combinations(late_labels, early_size):
            early_mask = sum(1 << label for label in early_labels)
            early_states = [row[early_mask] for row in states]
            earlier = Counter(early_states)
            for first, a in earlier.items():
                for second, b in later.items():
                    distinct[first, second] += a * b
            for first, second in zip(early_states, late_states):
                distinct[first, second] -= 1
                diagonal[first, second] += 1
    return +distinct, diagonal


def main():
    cases = 0
    distinct_bins = 0
    diagonal_bins = 0
    complement_dualities = 0
    for q, sizes in ((3, ((1, 2), (2, 3))),
                     (4, ((2, 3), (2, 4))),
                     (5, ((2, 4), (3, 5))),
                     (7, ((3, 5), (4, 6))),
                     (8, ((3, 5), (4, 6))),
                     (9, ((3, 5), (4, 6))),
                     (11, ((3, 5), (4, 6))),
                     (13, ((6, 8),))):
        for early_size, late_size in sizes:
            measured, same = direct_rows(q, early_size, late_size)
            calculated = distinct_pair_rows(q, early_size, late_size)
            calculated_same = diagonal_rows(q, early_size, late_size)
            assert measured == calculated, (q, early_size, late_size, measured - calculated,
                                            calculated - measured)
            assert same == calculated_same, (q, early_size, late_size, same - calculated_same,
                                             calculated_same - same)

            def complement(state, sample_size):
                fixed, chords, sampled_fixed = state
                return (fixed, (q + 1 - fixed) // 2 - sample_size + sampled_fixed + chords,
                        fixed - sampled_fixed)

            reversed_sizes = (q + 1 - late_size, q + 1 - early_size)
            reversed_distinct = Counter({
                (complement(right, late_size), complement(left, early_size)): count
                for (left, right), count in calculated.items()
            })
            reversed_diagonal = Counter({
                (complement(right, late_size), complement(left, early_size)): count
                for (left, right), count in calculated_same.items()
            })
            assert reversed_distinct == distinct_pair_rows(q, *reversed_sizes)
            assert reversed_diagonal == diagonal_rows(q, *reversed_sizes)
            complement_dualities += 1
            cases += 1
            distinct_bins += len(calculated)
            diagonal_bins += len(calculated_same)
    q, early_size, late_size = 13, 6, 8
    distinct = distinct_pair_rows(q, early_size, late_size)
    diagonal = diagonal_rows(q, early_size, late_size)
    samples = comb(q + 1, late_size) * comb(late_size, early_size)

    def early_event(state):
        return state[1] >= 3

    def complement_event(state):
        fixed, chords, sampled_fixed = state
        return chords + sampled_fixed - fixed // 2 >= 4

    early_mean = Fraction(sum(count * early_event(left)
                              for (left, right), count in diagonal.items()), samples)
    complement_mean = Fraction(sum(count * complement_event(right)
                                   for (left, right), count in diagonal.items()), samples)
    joint = Fraction(sum(count * early_event(left) * complement_event(right)
                         for (left, right), count in (distinct + diagonal).items()), samples)
    covariance = joint - early_mean * complement_mean
    assert (early_mean, complement_mean, covariance) == (Fraction(50, 33),
                                                        Fraction(50, 33), Fraction(386, 7623))
    return {"ok": True, "exact_nested_tables": cases,
            "distinct_pair_bins": distinct_bins, "diagonal_bins": diagonal_bins,
            "complement_dualities": complement_dualities,
            "q13_complement_covariance": str(covariance)}


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True))

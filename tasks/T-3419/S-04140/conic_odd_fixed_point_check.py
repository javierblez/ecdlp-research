"""Verify split fixed-point multiplicities and odd complement counts."""

import json
from collections import Counter
from itertools import combinations
from math import comb
from random import Random

from conic_binary_fixed_point_check import occupied
from conic_general_center_moments import prime_characteristic
from conic_marked_support_pairs import equal_support_pairs, odd_width_two
from conic_moment_direct_oracle import PlaneChordOracle


def centers_and_marks(oracle):
    full = (1 << (oracle.q + 1)) - 1
    centers = [(full ^ sum(chords), chords) for chords in oracle.center_chords]
    split = [(fixed, chords) for fixed, chords in centers if fixed]
    assert len(split) == oracle.q*(oracle.q+1)//2
    assert all(fixed.bit_count() == 2 for fixed, _ in split)
    return centers, split


def marked_weights(split_centers, r, fixed_count):
    weights = Counter()
    for fixed, chords in split_centers:
        if fixed_count == 2:
            marks = (fixed,)
        else:
            first = fixed & -fixed
            marks = (first, fixed ^ first)
        for selected in combinations(chords, r):
            endpoints = sum(selected)
            for mark in marks:
                weights[endpoints | mark] += 1
    return weights


def verify_complements(q, centers):
    full = (1 << (q+1)) - 1
    if q <= 7:
        omissions = range(1 << (q+1))
    else:
        generator = Random(q)
        omissions = [generator.getrandbits(q+1) for _ in range(128)]
    checked = 0
    for omitted in omissions:
        complement = full ^ omitted
        floor = (q+1)//2 - omitted.bit_count()
        original = []
        nested = []
        for fixed, chords in centers:
            marks = (fixed & omitted).bit_count()
            inside = occupied(chords, omitted)
            outside = occupied(chords, complement)
            assert outside == floor + inside + (marks-1 if fixed else 0)
            original.append((bool(fixed), inside, marks))
            nested.append(outside)
        for r in (1, 2, 3):
            measured = sum(count >= floor + r + 1 for count in nested)
            measured -= sum(count >= r + 1 for _, count, _ in original)
            predicted = sum(split and count == r and marks == 2
                            for split, count, marks in original)
            predicted -= sum(split and count == r + 1 and marks == 0
                             for split, count, marks in original)
            assert measured == predicted
            checked += 1
    return checked


def run():
    cases = 0
    rows = []
    for q in (3, 5, 7, 9, 11, 13, 27):
        oracle = PlaneChordOracle(q)
        centers, split = centers_and_marks(oracle)
        harmonics = marked_weights(split, 1, 2)
        multiplicity = 6 if prime_characteristic(q) == 3 else 2
        assert set(harmonics.values()) == {multiplicity}
        assert len(harmonics) * multiplicity == q*(q*q-1)//4
        codegree = Counter()
        for mask in harmonics:
            left = mask
            while left:
                bit = left & -left
                codegree[mask ^ bit] += 1
                left ^= bit
        assert len(set(codegree.values())) == 1
        assert sum(codegree.values()) == 4*len(harmonics)

        duplicates = {}
        for marked_count in (1, 2):
            weights = marked_weights(split, 2, marked_count)
            count = len(split)*comb(2, marked_count)*comb((q-1)//2, 2)
            assert sum(weights.values()) == count
            duplicates[marked_count] = sum(v*(v-1) for v in weights.values())
            assert duplicates[marked_count] == equal_support_pairs(q, 2, marked_count)
            assert duplicates[marked_count] == odd_width_two(q, marked_count)
        cases += verify_complements(q, centers)
        rows.append({"q": q, "harmonic_blocks": len(harmonics), "centers_per_block": multiplicity,
                     "ordered_r2_equal_support_pairs_by_fixed_count": duplicates})
    return {"ok": True, "fields": rows, "complement_threshold_checks": cases}


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))

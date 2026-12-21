"""Verify binary marked witness multiplicities and the complement identity."""

import json
from collections import Counter
from itertools import combinations
from math import comb
from random import Random

from conic_marked_support_pairs import binary_width_three, equal_support_pairs
from conic_moment_direct_oracle import PlaneChordOracle


def centers_with_fixed_labels(oracle):
    full = (1 << (oracle.q + 1)) - 1
    result = []
    for chords in oracle.center_chords:
        if not chords:
            continue
        fixed_mask = full ^ sum(chords)
        assert fixed_mask.bit_count() == 1
        result.append((fixed_mask.bit_length()-1, chords))
    assert len(result) == oracle.q**2 - 1
    return result


def pointed_witnesses(centers, r):
    return Counter((fixed, (1 << fixed) | sum(rows))
                   for fixed, chords in centers for rows in combinations(chords, r))


def pointed_planes(oracle):
    """Construct the same pointed blocks by affine summation with no chords."""
    q, field = oracle.q, oracle.field
    for fixed in range(q+1):
        labels = [x for x in range(q+1) if x != fixed]
        if fixed == q:
            chart = {x: x for x in labels}
        else:
            chart = {x: (0 if x == q else field.inv[field.sub[x][fixed]]) for x in labels}
        for i, j, k, l in combinations(labels, 4):
            if chart[i] ^ chart[j] ^ chart[k] ^ chart[l] == 0:
                yield fixed, (1 << fixed) | (1 << i) | (1 << j) | (1 << k) | (1 << l)


def occupied(chords, mask):
    return sum(mask & edge == edge for edge in chords)


def check_complements(oracle, centers):
    q = oracle.q
    full = (1 << (q+1)) - 1
    if q <= 8:
        masks = range(1 << (q+1))
    else:
        generator = Random(q)
        masks = [generator.getrandbits(q+1) for _ in range(128)]
    checked = 0
    for missing in masks:
        support = full ^ missing
        floor = q//2 - missing.bit_count()
        minority = [(occupied(chords, missing), (missing >> fixed) & 1)
                    for fixed, chords in centers]
        majority = [occupied(chords, support) for _, chords in centers]
        assert majority == [floor + count + flag for count, flag in minority]
        for r in (2, 3, 4):
            shifted = sum(count >= floor + r + 1 for count in majority)
            opposite = sum(count >= r + 1 for count, _ in minority)
            marked = sum(count == r and flag for count, flag in minority)
            assert shifted - opposite == marked
            checked += 1
    return checked


def run():
    checks = 0
    rows = []
    for q in (4, 8, 16, 32):
        oracle = PlaneChordOracle(q)
        centers = centers_with_fixed_labels(oracle)
        pointed = pointed_witnesses(centers, 2)
        assert set(pointed) == set(pointed_planes(oracle))
        assert set(pointed.values()) == {3}
        assert len(pointed) * 3 == (q*q - 1) * comb(q//2, 2)

        support_marks = Counter(mask for _, mask in pointed)
        assert set(support_marks.values()) <= {1, 5}
        n_sublines = sum(count == 5 for count in support_marks.values())
        assert n_sublines == (q*(q*q-1)//60 if q % 3 == 1 else 0)
        degree_four = Counter()
        for _, mask in pointed:
            left = mask
            while left:
                bit = left & -left
                degree_four[mask ^ bit] += 1
                left ^= bit
        max_four = max(degree_four.values())
        assert max_four <= 5

        shared_supports = {}
        limit = min(q//2, 3 if q >= 32 else 4)
        for r in range(3, limit+1):
            unpointed = Counter()
            marked = pointed_witnesses(centers, r)
            for (_, mask), count in marked.items():
                unpointed[mask] += count
            assert sum(unpointed.values()) == (q*q-1)*comb(q//2, r)
            shared_supports[r] = sum(count*(count-1) for count in unpointed.values())
            assert shared_supports[r] == equal_support_pairs(q, r, 1)
            if r == 3:
                assert shared_supports[r] == binary_width_three(q)
        checks += check_complements(oracle, centers)
        rows.append({"q": q, "pointed_planes": len(pointed), "f4_sublines": n_sublines,
                     "max_degree_four": max_four, "ordered_equal_support_pairs": shared_supports})
    return {"ok": True, "complement_threshold_checks": checks, "fields": rows}


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))

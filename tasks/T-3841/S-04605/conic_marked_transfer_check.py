"""Compare all pair and one-center chord-and-mark bins with direct geometry."""

import json
from collections import Counter
from itertools import combinations

from conic_marked_transfer import marked_tables, one_center_rows, moments
from conic_moment_direct_oracle import PlaneChordOracle


def direct_tables(q, sizes):
    oracle = PlaneChordOracle(q)
    full = (1 << (q+1))-1
    centers = [(full ^ sum(edges), edges) for edges in oracle.center_chords if edges]
    all_pairs = {n: Counter() for n in sizes}
    all_singles = {n: Counter() for n in sizes}
    for n in sizes:
        for support in combinations(range(q+1), n):
            mask = sum(1 << x for x in support)
            states = Counter((fixed.bit_count(), sum(edge & mask == edge for edge in chords),
                              (fixed & mask).bit_count()) for fixed, chords in centers)
            all_singles[n].update(states)
            for a, ab in states.items():
                for b, bb in states.items():
                    value = ab*(bb-int(a == b))
                    if value:
                        all_pairs[n][a, b] += value
    return all_pairs, all_singles


def run():
    cases = 0
    nonzero = 0
    for q in (3, 4, 5, 7, 8, 9, 11, 13):
        sizes = tuple(sorted({0, 2, 3, 4, min(q, 6), q-1, q+1}))
        wanted, single = direct_tables(q, sizes)
        got = marked_tables(q, sizes)
        for n in sizes:
            assert wanted[n] == got[n], (q, n, wanted[n]-got[n], got[n]-wanted[n])
            assert single[n] == Counter(dict(one_center_rows(q, n))), (q, n)
            cases += 1
            nonzero += len(wanted[n])
    sample = marked_tables(13, [6])[6]
    one, complement, covariance = moments(13, 6, sample,
        lambda state: state[1] >= 3,
        lambda state: state[1]+state[2]-state[0]//2 >= 3)
    return {"ok": True, "exact_table_cases": cases, "ordered_pair_bins": nonzero,
            "q13_sample_mean": str(one), "q13_complement_mean": str(complement),
            "q13_complement_covariance": str(covariance)}


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))

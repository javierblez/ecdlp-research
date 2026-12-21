"""Exhaustively check the finite conditional appearance-rank coupling."""

import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb, factorial


def relocate(permutation, labels, ranks):
    source = frozenset(i for i, label in enumerate(permutation) if label in labels)
    reordered = list(permutation)
    for vacant, displaced in zip(sorted(source-ranks), sorted(ranks-source)):
        reordered[vacant] = permutation[displaced]
    for position, label in zip(sorted(ranks), (permutation[i] for i in sorted(source))):
        reordered[position] = label
    return tuple(reordered)


def appearance(permutation, labels, horizon):
    observed = [i+1 for i, label in enumerate(permutation[:horizon]) if label in labels]
    return max(observed) if len(observed) == len(labels) else None


def check(n_total, horizon, k_a, k_b):
    atoms = frozenset(range(k_a))
    disjoint = frozenset(range(k_a, k_a+k_b))
    overlap = frozenset(range(k_a-1, k_a-1+k_b))
    permutations_all = tuple(permutations(range(n_total)))
    trials = 0
    cases = 0
    cumulative = Fraction()
    for rank in range(k_a, horizon+1):
        targets = tuple(frozenset((*earlier, rank-1))
                        for earlier in combinations(range(rank-1), k_a-1))
        total_overlap = 0
        for target in targets:
            lottery = Counter()
            disjoint_original = disjoint_changes = 0
            for original in permutations_all:
                moved = relocate(original, atoms, target)
                assert appearance(moved, atoms, horizon) == rank
                lottery[moved] += 1
                original_mark = appearance(original, disjoint, horizon)
                moved_mark = appearance(moved, disjoint, horizon)
                if original_mark is not None:
                    disjoint_original += 1
                if original_mark != moved_mark:
                    assert original_mark is not None
                    assert any(original[i] in disjoint for i in target)
                    disjoint_changes += 1
                total_overlap += appearance(moved, overlap, horizon) is not None
                trials += 1
            assert len(lottery) == factorial(k_a)*factorial(n_total-k_a)
            assert set(lottery.values()) == {comb(n_total, k_a)}
            assert disjoint_changes*horizon <= disjoint_original*k_a*k_b
            cases += 1
        rank_probability = Fraction(len(targets), comb(n_total, k_a))
        cumulative += rank_probability * Fraction(total_overlap, len(targets)*len(permutations_all))
    union = atoms | overlap
    assert cumulative == Fraction(comb(horizon, len(union)), comb(n_total, len(union)))
    return trials, cases


def run():
    cases = trials = 0
    for args in ((5, 4, 2, 1), (6, 5, 2, 2), (6, 6, 3, 2), (7, 5, 2, 3), (7, 6, 3, 3)):
        count, targets = check(*args)
        trials += count
        cases += targets
    return {"ok": True, "target_rank_sets": cases, "conditional_coupling_trials": trials}


if __name__ == "__main__":
    print(json.dumps(run(), sort_keys=True))

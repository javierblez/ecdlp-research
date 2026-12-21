"""Direct nested-arrival check of two-time quadratic chord covariance."""

import json
from fractions import Fraction
from itertools import combinations, product

from conic_moment_direct_oracle import PlaneChordOracle
from conic_fixed_nested_covariance import direct_checks as fixed_size_kernel_checks
from conic_fixed_nested_covariance import pair_covariance


def scaled_score(mask, edges, paired, numerator, denominator):
    completed = sum(mask & edge == edge for edge in edges)
    occupied = (mask & paired).bit_count()
    return denominator**2 * completed - denominator * numerator * occupied + len(edges) * numerator**2


def verify_field(q, early_numerator, late_numerator, denominator):
    oracle = PlaneChordOracle(q)
    centers = [tuple(edges) for edges in oracle.center_chords if edges]
    first, shared = next((a, b) for a, b in combinations(centers, 2) if set(a) & set(b))
    disjoint = next(b for b in centers if not set(first) & set(b))
    pairs = ((first, first), (first, shared), (first, disjoint))
    all_centers = (first, shared, disjoint)
    early_scores = {}
    late_scores = {}
    for edges in all_centers:
        paired = 0
        for edge in edges:
            paired |= edge
        early_scores[edges] = [scaled_score(mask, edges, paired, early_numerator, denominator)
                               for mask in range(1 << (q + 1))]
        late_scores[edges] = [scaled_score(mask, edges, paired, late_numerator, denominator)
                              for mask in range(1 << (q + 1))]

    total = {(a, b): 0 for a, b in pairs}
    means = {(edges, step): 0 for edges in all_centers for step in (0, 1)}
    weights = (early_numerator, late_numerator - early_numerator, denominator - late_numerator)
    for states in product(range(3), repeat=q + 1):
        early_mask = 0
        late_mask = 0
        weight = 1
        for label, state in enumerate(states):
            weight *= weights[state]
            if state == 0:
                early_mask |= 1 << label
                late_mask |= 1 << label
            elif state == 1:
                late_mask |= 1 << label
        for edges in all_centers:
            means[edges, 0] += weight * early_scores[edges][early_mask]
            means[edges, 1] += weight * late_scores[edges][late_mask]
        for first_center, second_center in pairs:
            total[first_center, second_center] += (weight * early_scores[first_center][early_mask]
                                                    * late_scores[second_center][late_mask])

    assert all(value == 0 for value in means.values())
    for first_center, second_center in pairs:
        shared_chords = len(set(first_center) & set(second_center))
        expected = shared_chords * (early_numerator * (denominator - late_numerator))**2
        assert total[first_center, second_center] == expected * denominator**(q + 1)
        # The common denominator of both scores is denominator squared.
        actual = Fraction(total[first_center, second_center], denominator**(q + 5))
        assert actual == shared_chords * Fraction(early_numerator * (denominator - late_numerator), denominator**2)**2
    return len(pairs)


def verify_fixed_field(q):
    oracle = PlaneChordOracle(q)
    size = q + 1
    early_size = max(1, size // 3)
    late_size = min(size - 1, 2 * size // 3)
    p_early = Fraction(early_size, size)
    p_late = Fraction(late_size, size)
    centers = [tuple(edges) for edges in oracle.center_chords if edges]
    first, shared = next((a, b) for a, b in combinations(centers, 2) if set(a) & set(b))
    disjoint = next(b for b in centers if not set(first) & set(b))
    pairs = ((first, first), (first, shared), (first, disjoint))
    selected = (first, shared, disjoint)
    vertex_edges = {edges: tuple(tuple(i for i in range(size) if edge & (1 << i))
                                 for edge in edges) for edges in selected}
    totals = {(red, blue): Fraction() for red, blue in pairs}
    early_means = {edges: Fraction() for edges in selected}
    late_means = {edges: Fraction() for edges in selected}
    configurations = 0
    for late_tuple in combinations(range(size), late_size):
        late_set = set(late_tuple)
        late_scores = {edges: sum((int(x in late_set) - p_late)
                                  * (int(y in late_set) - p_late)
                                  for x, y in vertex_edges[edges]) for edges in selected}
        for early_tuple in combinations(late_tuple, early_size):
            early_set = set(early_tuple)
            early_scores = {edges: sum((int(x in early_set) - p_early)
                                       * (int(y in early_set) - p_early)
                                       for x, y in vertex_edges[edges]) for edges in selected}
            for edges in selected:
                early_means[edges] += early_scores[edges]
                late_means[edges] += late_scores[edges]
            for red, blue in pairs:
                totals[red, blue] += early_scores[red] * late_scores[blue]
            configurations += 1
    for edges in selected:
        assert early_means[edges] / configurations == (-len(edges) * p_early
                * (1 - p_early) / (size - 1))
        assert late_means[edges] / configurations == (-len(edges) * p_late
                * (1 - p_late) / (size - 1))
    for red, blue in pairs:
        observed = (totals[red, blue] / configurations
                    - early_means[red] * late_means[blue] / configurations**2)
        predicted, _ = pair_covariance(size, early_size, late_size,
                                       vertex_edges[red], vertex_edges[blue])
        assert observed == predicted
    return len(pairs)


def main():
    checks = 0
    for q in (3, 4, 5, 7, 8, 9, 11):
        for a, b, d in ((1, 2, 4), (1, 2, 3)):
            checks += verify_field(q, a, b, d)
    fixed_conic_checks = sum(verify_fixed_field(q) for q in (3, 4, 5, 7, 8, 9))
    return {"ok": True, "fields": [3, 4, 5, 7, 8, 9, 11],
            "exact_nested_covariances": checks,
            "fixed_size_kernel_checks": fixed_size_kernel_checks(),
            "exact_fixed_conic_covariances": fixed_conic_checks}


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True))

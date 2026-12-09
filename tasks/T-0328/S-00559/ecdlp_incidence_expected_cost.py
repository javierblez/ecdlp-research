"""Exact query costs for Boolean incidence on small synthetic point sets."""

import json
from fractions import Fraction
from functools import lru_cache
from math import isqrt


def is_prime(value):
    return value > 1 and all(value % d for d in range(2, isqrt(value) + 1))


def point_set(prime, constant):
    assert is_prime(prime) and prime % 3 == 1 and constant % prime != 0
    points = tuple(
        (x, y)
        for x in range(prime)
        for y in range(prime)
        if (y * y - x**3 - constant) % prime == 0
    )
    assert is_prime(len(points) + 1) and len(points) + 1 > 3
    return points


def incidence_masks(prime, points):
    masks = set()
    for intercept in range(prime):
        masks.add(sum(1 << i for i, (x, _) in enumerate(points) if x == intercept))
        for slope in range(prime):
            masks.add(
                sum(
                    1 << i
                    for i, (x, y) in enumerate(points)
                    if (y - slope * x) % prime == intercept
                )
            )
    masks.discard(0)
    assert all(mask.bit_count() <= 3 for mask in masks)
    return masks


def abstract_zero_error_cost(population):
    costs = [0, 0, 2, 5, 8]
    for n in range(5, population + 1):
        costs.append(n + 5 + costs[n - 3])
    return costs[population]


def optimize_fixture(prime, constant):
    points = point_set(prime, constant)
    size = len(points)
    masks = incidence_masks(prime, points)
    assert len({y for _, y in points}) * 3 == size
    for ordinate in {y for _, y in points}:
        block = sum(1 << i for i, (_, y) in enumerate(points) if y == ordinate)
        assert block in masks and block.bit_count() == 3

    @lru_cache(maxsize=None)
    def exact(active):
        n = active.bit_count()
        if n == 0:
            return (0,)
        costs = [0, 0] + [None] * (n - 1)
        # A query and its complement give the same total length. Skip both
        # degenerate queries and repeat splits that arise from different lines.
        splits = set()
        for query in masks:
            yes = active & query
            no = active ^ yes
            if yes and no:
                splits.add((min(yes, no), max(yes, no)))
        for yes, no in splits:
            for hit_yes, cost_yes in enumerate(exact(yes)):
                if cost_yes is None:
                    continue
                for hit_no, cost_no in enumerate(exact(no)):
                    if cost_no is None:
                        continue
                    hits = hit_yes + hit_no
                    cost = n + cost_yes + cost_no
                    if costs[hits] is None or cost < costs[hits]:
                        costs[hits] = cost
        return tuple(costs)

    full_mask = (1 << size) - 1
    for active in range(full_mask + 1):
        attainable = exact(active)
        assert attainable[-1] is not None
        assert attainable[-1] >= abstract_zero_error_cost(active.bit_count())
    frontier = exact(full_mask)
    assert all(cost is not None for cost in frontier)
    triples = size // 3
    full_cost = (3 * triples**2 + 13 * triples - 6) // 2
    assert frontier[-1] == full_cost
    for hits, cost in enumerate(frontier):
        assert (size - 1) * cost >= full_cost * (hits - 1)
    for hits in range(1, size + 1):
        mixing_weight = Fraction(hits - 1, size - 1)
        success = (1 - mixing_weight) / size + mixing_weight
        assert success == Fraction(hits, size)
        assert mixing_weight * full_cost / size <= Fraction(frontier[hits], size)
    return {
        "p": prime,
        "b": constant,
        "affine_points": size,
        "query_masks": len(masks),
        "candidate_subsets": exact.cache_info().currsize,
        "full_path_length": full_cost,
        "deterministic_costs_by_correct_labels": list(frontier),
        "full_expected_queries": str(Fraction(full_cost, size)),
    }


def main():
    fixtures = [optimize_fixture(p, b) for p, b in ((7, 5), (7, 3), (19, 2))]
    print(json.dumps({
        "ok": True,
        "fixtures": len(fixtures),
        "candidate_subsets": sum(fixture["candidate_subsets"] for fixture in fixtures),
        "full_path_lengths": [fixture["full_path_length"] for fixture in fixtures],
        "curves": fixtures,
    }, separators=(",", ":")))


if __name__ == "__main__":
    main()

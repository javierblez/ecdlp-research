#!/usr/bin/env python3
"""Exact weighted heavy-atom ordering for T-2410."""
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product

RADII = (7, 11, 13, 17, 19)
RESIDUAL_COSTS = tuple(Fraction(x) for x in (1, 2, 3, 5, 8))
COST_VALUES = (1, 2, 3, 7)

def mass_grids(r, m):
    def rec(prefix, remaining, maximum):
        if len(prefix) == m:
            if remaining > 0:
                yield tuple(prefix)
            return
        for a in range(maximum, 0, -1):
            if a > remaining:
                continue
            yield from rec(prefix + [a], remaining - a, a)
    yield from rec([], r - 1, r - m)

def fixed_cost(masses, weights, order, residual):
    tail = 1 - sum(masses)
    atom = sum(masses[index] * sum(weights[j] for j in order[:position + 1]) for position, index in enumerate(order))
    return atom + tail * (sum(weights) + residual)

def ratio_order(masses, weights):
    return tuple(sorted(range(len(masses)), key=lambda i: (-Fraction(masses[i], weights[i]), i)))

def adaptive_optimum(masses, weights, residual):
    m = len(masses)
    tail = 1 - sum(masses)
    totals = {mask: tail + sum(masses[i] for i in range(m) if mask & (1 << i)) for mask in range(1 << m)}
    @lru_cache(None)
    def value(mask):
        if mask == 0:
            return residual, ()
        best, best_order = None, None
        for i in range(m):
            if not mask & (1 << i):
                continue
            child, order = value(mask ^ (1 << i))
            score = weights[i] + (1 - masses[i] / totals[mask]) * child
            candidate = (i,) + order
            if best is None or score < best or (score == best and candidate < best_order):
                best, best_order = score, candidate
        return best, best_order
    return value((1 << m) - 1)

def compute():
    cells = []
    policies = {}
    for r in RADII:
        for m in (2, 3):
            for counts in mass_grids(r, m):
                masses = tuple(Fraction(a, r) for a in counts)
                for weights in product(COST_VALUES, repeat=m):
                    ratio = ratio_order(masses, weights)
                    mass_order = tuple(range(m))
                    for residual in RESIDUAL_COSTS:
                        ratio_cost = fixed_cost(masses, weights, ratio, residual)
                        mass_cost = fixed_cost(masses, weights, mass_order, residual)
                        adaptive, adaptive_order = adaptive_optimum(masses, weights, residual)
                        permutation_optimum = min(fixed_cost(masses, weights, order, residual)
                                                  for order in permutations(range(m)))
                        assert adaptive == ratio_cost == permutation_optimum
                        assert mass_cost >= ratio_cost
                        assert all(ratio_cost <= fixed_cost(masses, weights, order, residual)
                                   for order in permutations(range(m)))
                        regret = mass_cost - ratio_cost
                        cell = {"r": r, "m": m, "counts": counts, "weights": weights,
                                "residual": str(residual), "ratio_order": ratio,
                                "ratio_cost_num": ratio_cost.numerator,
                                "ratio_cost_den": ratio_cost.denominator,
                                "mass_cost_num": mass_cost.numerator,
                                "mass_cost_den": mass_cost.denominator,
                                "adaptive_cost_num": adaptive.numerator,
                                "adaptive_order": adaptive_order,
                                "mass_only_regret_num": regret.numerator,
                                "mass_only_regret_den": regret.denominator,
                                "ratio_order_changed": ratio != mass_order}
                        cells.append(cell)
                        if adaptive > permutation_optimum:
                            raise AssertionError("unexpected adaptive gain")
    strict = [c for c in cells if c["adaptive_cost_num"] != c["ratio_cost_num"]]
    for c in cells:
        if all(w == 1 for w in c["weights"]):
            masses = tuple(Fraction(a, c["r"]) for a in c["counts"])
            tail = 1 - sum(masses)
            order = c["ratio_order"]
            expected = (sum((position + 1) * masses[index] for position, index in enumerate(order)) +
                        tail * (c["m"] + Fraction(c["residual"])))
            assert expected.numerator == c["ratio_cost_num"]
    changed = [c for c in cells if c["ratio_order_changed"]]
    max_regret = max(cells, key=lambda c: Fraction(c["mass_only_regret_num"], c["mass_only_regret_den"]))
    summary = {
        "schema": "t2410-summary-v1",
        "exact_cells": len(cells),
        "ratio_order_changes": len(changed),
        "mass_only_positive_regret_cells": sum(c["mass_only_regret_num"] > 0 for c in cells),
        "max_mass_only_regret": str(Fraction(max_regret["mass_only_regret_num"], max_regret["mass_only_regret_den"])),
        "max_regret_example": max_regret,
        "strict_adaptive_gain_cells": len(strict),
        "policy_cells": len(policies),
        "all_permutations_and_adaptive_match": True,
        "unit_cost_specialization_checked": True,
        "no_wall_clock_or_o_sqrt_claim": True,
    }
    return {"cells": cells, "summary": summary}, policies

if __name__ == "__main__":
    import json
    result, _ = compute()
    print(json.dumps(result["summary"], indent=2))

#!/usr/bin/env python3
"""Exact finite adaptive atom-checking DP and exhaustive order verification."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations

RADII = (7, 11, 13, 17, 19)
RESIDUAL_COSTS = tuple(Fraction(x) for x in (1, 2, 3, 5, 8))

def mass_grids(r, m):
    # Integer ticket counts give exact masses a_i/r with a_1>=...>=a_m>=1.
    def rec(prefix, remaining, maximum):
        if len(prefix) == m:
            if remaining > 0:  # nonempty tail
                yield tuple(prefix)
            return
        for a in range(maximum, 0, -1):
            if a > remaining:
                continue
            yield from rec(prefix + [a], remaining - a, a)
    yield from rec([], r - 1, r - m)

def fixed_order_cost(masses, order, residual):
    tail = 1 - sum(masses)
    return (sum((position + 1) * masses[index] for position, index in enumerate(order)) +
            tail * (len(masses) + residual))

def adaptive_optimum(masses, residual):
    m = len(masses)
    tail = 1 - sum(masses)
    remaining_mass = {}
    for mask in range(1 << m):
        remaining_mass[mask] = tail + sum(masses[i] for i in range(m) if mask & (1 << i))
    @lru_cache(None)
    def value(mask):
        if mask == 0:
            return residual, ()
        total = remaining_mass[mask]
        best = None
        best_order = None
        for i in range(m):
            if not mask & (1 << i):
                continue
            child, order = value(mask ^ (1 << i))
            score = 1 + (1 - masses[i] / total) * child
            candidate = (i,) + order
            if best is None or score < best or (score == best and candidate < best_order):
                best, best_order = score, candidate
        return best, best_order
    return value((1 << m) - 1)

def compute():
    rows = []
    for r in RADII:
        for m in (2, 3):
            for counts in mass_grids(r, m):
                masses = tuple(Fraction(a, r) for a in counts)
                for residual in RESIDUAL_COSTS:
                    descending = fixed_order_cost(masses, tuple(range(m)), residual)
                    adaptive, order = adaptive_optimum(masses, residual)
                    permutation_optimum = min(fixed_order_cost(masses, order_i, residual)
                                              for order_i in permutations(range(m)))
                    assert adaptive == descending == permutation_optimum
                    assert all(descending <= fixed_order_cost(masses, order_i, residual)
                               for order_i in permutations(range(m)))
                    rows.append({"r": r, "m": m, "counts": counts,
                                 "residual": str(residual),
                                 "descending_cost": str(descending),
                                 "adaptive_cost": str(adaptive),
                                 "adaptive_order_one_based": tuple(i + 1 for i in order),
                                 "all_permutations_checked": True})
    return rows

if __name__ == "__main__":
    import json
    rows = compute()
    print(json.dumps({"cells": len(rows), "mismatches": 0,
                      "mass_grids": sum(1 for r in RADII for m in (2, 3) for _ in mass_grids(r, m))}))

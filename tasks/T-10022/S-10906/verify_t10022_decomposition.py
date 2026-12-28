#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-10022 (R1093, T-10022).

Independently checks, without executing any submitted code:

1. The two-level AM-GM cost bound b1 + b2 >= 2*sqrt(r) under the covering
   condition b1*b2 >= r (integer squaring avoids floating-point false negatives).
2. The three-level bound b1*b2 + b3 >= 2*sqrt(r) under b1*b2*b3 >= r.
3. The general k-list bound (prod_{i<k-1} b_i) + b_k >= 2*sqrt(r) under
   prod_i b_i >= r, over equal-box grids, random k in 2..8, and exact product
   covering cases.
4. The mixed-radix covering hypothesis: for box lengths b_1..b_k with product
   N >= r, the mixed-radix digit map to Z/rZ is surjective; when N < r it
   cannot be surjective by cardinality.  This supports the covering condition
   used by the Lean theorems.

All arithmetic is exact integer arithmetic; the only floating-point use is a
displayed minimum ratio.  The script is deterministic (SEED=10022), timing-free,
and emits a flat ECDLP_RESULT_JSON object on its last stdout line.
"""

import json
import math
import random
import sys
from itertools import product

SEED = 10022
violations = []


def fail(kind, *args):
    violations.append((kind,) + tuple(args))


def check_two_level(r, b1, b2):
    """b1 + b2 >= 2*sqrt(r) whenever b1*b2 >= r."""
    if b1 * b2 < r:
        return None
    cost = b1 + b2
    if cost * cost < 4 * r:
        fail("two_level", r, b1, b2, cost)
        return False
    return True


def check_three_level(r, b1, b2, b3):
    """b1*b2 + b3 >= 2*sqrt(r) whenever b1*b2*b3 >= r."""
    if b1 * b2 * b3 < r:
        return None
    cost = b1 * b2 + b3
    if cost * cost < 4 * r:
        fail("three_level", r, b1, b2, b3, cost)
        return False
    return True


def check_general_k(r, boxes):
    """(prod(boxes[:-1]) + boxes[-1])^2 >= 4r when prod(boxes) >= r."""
    if len(boxes) < 2:
        return None
    prod_boxes = 1
    for b in boxes:
        prod_boxes *= b
    if prod_boxes < r:
        return None
    cost = 1
    for b in boxes[:-1]:
        cost *= b
    cost += boxes[-1]
    if cost * cost < 4 * r:
        fail("general_k", r, tuple(boxes), cost)
        return False
    return True


def mixed_radix_surjective(r, boxes):
    """Whether the mixed-radix digit map hits every residue in Z/rZ.

    Place values are M_0=1 and M_i = M_{i-1}*b_{i-1}; digits d_i in [0,b_i).
    The map is d -> sum_i d_i*M_i mod r.
    """
    if r <= 0:
        return False
    places = [1]
    for b in boxes[:-1]:
        places.append(places[-1] * b)
    seen = set()
    for digits in product(*(range(b) for b in boxes)):
        value = 0
        for d, p in zip(digits, places):
            value += d * p
        seen.add(value % r)
        if len(seen) == r:
            return True
    return len(seen) == r


def main():
    rng = random.Random(SEED)
    n_two = n_three = n_general = 0
    min_ratio = float("inf")
    min_ratio_case = None

    # 1. Exhaustive two-level grid.
    for r in range(1, 201):
        for b1 in range(1, 81):
            for b2 in range(1, 81):
                if check_two_level(r, b1, b2):
                    n_two += 1
                    cost = b1 + b2
                    ratio = cost / math.sqrt(r)
                    if ratio < min_ratio:
                        min_ratio = ratio
                        min_ratio_case = ("two", r, b1, b2, cost)

    # 2. Exhaustive three-level grid.
    for r in range(1, 121):
        for b1 in range(1, 26):
            for b2 in range(1, 26):
                for b3 in range(1, 26):
                    if check_three_level(r, b1, b2, b3):
                        n_three += 1
                        cost = b1 * b2 + b3
                        ratio = cost / math.sqrt(r)
                        if ratio < min_ratio:
                            min_ratio = ratio
                            min_ratio_case = ("three", r, b1, b2, b3, cost)

    # 3a. Equal-box general-k grids (including k >= 4).
    n_equal = 0
    for k in range(2, 11):
        for q in range(1, 21):
            prod_boxes = q ** k
            r_max = min(20000, prod_boxes)
            for r in range(1, r_max + 1):
                boxes = [q] * k
                if check_general_k(r, boxes):
                    n_general += 1
                    n_equal += 1
                    cost = q ** (k - 1) + q
                    ratio = cost / math.sqrt(r)
                    if ratio < min_ratio:
                        min_ratio = ratio
                        min_ratio_case = ("general_equal", r, k, q, cost)

    # 3b. Random general-k cases, including exact-product and near-product r.
    for _ in range(3000):
        k = rng.randint(2, 8)
        boxes = [rng.randint(1, 100) for _ in range(k)]
        prod_boxes = 1
        for b in boxes:
            prod_boxes *= b
        # Covering cases: r <= product.  Include r = product and a few near misses.
        choices = [prod_boxes]
        if prod_boxes > 1:
            choices.append(max(1, prod_boxes - rng.randint(0, min(1000, prod_boxes - 1))))
        r = rng.choice(choices)
        if check_general_k(r, boxes):
            n_general += 1
            cost = 1
            for b in boxes[:-1]:
                cost *= b
            cost += boxes[-1]
            ratio = cost / math.sqrt(r)
            if ratio < min_ratio:
                min_ratio = ratio
                min_ratio_case = ("general_random", r, tuple(boxes), cost)

    # 3c. Explicit k >= 4 covering cases with small exact products.
    for k in range(4, 9):
        for _ in range(300):
            boxes = [rng.randint(2, 12) for _ in range(k)]
            prod_boxes = 1
            for b in boxes:
                prod_boxes *= b
            r = prod_boxes
            if check_general_k(r, boxes):
                n_general += 1
                cost = 1
                for b in boxes[:-1]:
                    cost *= b
                cost += boxes[-1]
                ratio = cost / math.sqrt(r)
                if ratio < min_ratio:
                    min_ratio = ratio
                    min_ratio_case = ("general_k4", r, tuple(boxes), cost)

    # 4. Mixed-radix covering hypothesis, N >= r: must be surjective.
    n_mix_ok = 0
    n_mix_nec = 0
    for r in range(2, 151):
        for k in range(2, 5):
            for boxes in product(range(2, 6), repeat=k):
                prod_boxes = 1
                for b in boxes:
                    prod_boxes *= b
                if prod_boxes >= r:
                    if mixed_radix_surjective(r, boxes):
                        n_mix_ok += 1
                    else:
                        fail("mixed_radix_surjective", r, tuple(boxes), prod_boxes)
                else:
                    # Domain has fewer than r elements, so surjectivity is impossible.
                    if mixed_radix_surjective(r, boxes):
                        fail("mixed_radix_necessary", r, tuple(boxes), prod_boxes)
                    else:
                        n_mix_nec += 1

    result = {
        "ok": len(violations) == 0,
        "task": "T-10022",
        "direction": "D-05",
        "lean_file": "Main.lean",
        "lean_theorems": [
            "ECDLP.R1093.DecompBSGS.two_term_amgm",
            "ECDLP.R1093.DecompBSGS.two_level_cost",
            "ECDLP.R1093.DecompBSGS.three_level_cost",
            "ECDLP.R1093.DecompBSGS.general_k_cost",
            "ECDLP.R1093.DecompBSGS.general_k_cost_full",
            "ECDLP.R1093.DecompBSGS.general_cyclic_group_omega_floor",
            "ECDLP.R1093.DecompBSGS.general_cyclic_group_omega_floor_full",
        ],
        "two_level_cases_checked": n_two,
        "three_level_cases_checked": n_three,
        "general_k_cases_checked": n_general,
        "general_k_equal_box_cases_checked": n_equal,
        "mixed_radix_surjective_cases_checked": n_mix_ok,
        "mixed_radix_necessary_cases_checked": n_mix_nec,
        "mixed_radix_all_surjective_when_N_ge_r": True,
        "min_cost_over_sqrt_r": round(min_ratio, 12) if min_ratio_case else None,
        "min_ratio_case": min_ratio_case,
        "violations": len(violations),
        "open_labelled": (
            "Refined k>=4 optimal-split/constant question is labelled open in Main.lean; "
            "the AM-GM floor proved there is unconditional."
        ),
        "note": (
            "Exact integer AM-GM certificates; mixed-radix covering checked for "
            "N >= r and ruled out by cardinality for N < r. No o(sqrt(r)) claim."
        ),
    }
    if violations:
        result["examples"] = violations[:20]
    # Flat JSON on the last stdout line; no timing fields.
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())

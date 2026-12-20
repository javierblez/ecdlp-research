#!/usr/bin/env python3
"""Compute every declared T-2389 cell and exact aggregate verdicts."""
from fractions import Fraction
from itertools import product
from exact import CASES, WEIGHT_VALUES, adaptive_optimum, adaptive_optimum_bruteforce
from exact import allocations, frontier, group_maps, success_count, success_count_slow

MODELS = ("bsgs", "collision")

def compute_all():
    rows = []
    adaptive_rows = []
    case0_maps = {}
    for case_idx, case in enumerate(CASES):
        vectors = list(product(WEIGHT_VALUES, repeat=len(case["r"])))
        unit_index = vectors.index((1,) * len(case["r"]))
        for model_idx, model in enumerate(MODELS):
            unit_frontier, _, _ = frontier(case, model, (1,) * len(case["r"]), 24)
            for weight_idx, weights in enumerate(vectors):
                front, maps, _ = frontier(case, model, weights, 24)
                if case_idx == 0:
                    case0_maps[model] = maps
                for row in front:
                    b = row["budget"]
                    unweighted = unit_frontier[b]
                    uq = unweighted["q"]
                    ucost = sum(weights[i] * uq[i] for i in range(len(weights)))
                    feasible = ucost <= b
                    q = row["q"] + (255,) * (4 - len(weights))
                    uq4 = uq + (255,) * (4 - len(weights))
                    rows.append({
                        "case": case_idx, "model": model_idx, "weights": weight_idx,
                        "budget": b, "cost": row["cost"], "q": q,
                        "success_num": row["success_num"],
                        "unweighted_success_num": unweighted["success_num"],
                        "unweighted_q": uq4, "unweighted_cost": ucost,
                        "feasible": feasible, "switch": q != uq4,
                    })
    # Full adaptive game trees are declared only for the small-state N=35 case.
    case = CASES[0]
    vectors = list(product(WEIGHT_VALUES, repeat=3))
    nonadaptive = {(r["weights"], r["budget"], r["model"]): r for r in rows if r["case"] == 0}
    for weight_idx, weights in enumerate(vectors):
        for b in range(25):
            optimum = adaptive_optimum(case, weights, b)
            collision = nonadaptive[weight_idx, b, 1]["success_num"]
            bsgs = nonadaptive[weight_idx, b, 0]["success_num"]
            brute = b <= 4
            if brute:
                assert adaptive_optimum_bruteforce(case, weights, b) == optimum
            adaptive_rows.append({"weights": weight_idx, "budget": b,
                                  "adaptive_num": optimum, "collision_num": collision,
                                  "bsgs_num": bsgs, "brute_checked": brute})
    # Independent, allocation-by-allocation slow verification for the whole small case.
    slow_checks = 0
    for model_idx, model in enumerate(MODELS):
        maps = case0_maps[model]
        seen = set()
        for weights in vectors:
            for q, _ in allocations(maps, weights, 24):
                if q in seen:
                    continue
                seen.add(q)
                assert success_count(maps, q) == success_count_slow(maps, q)
                slow_checks += 1
    # R60 anchor checks use the published values as external mathematical controls.
    anchors = []
    for model, b, q, wins in (("bsgs", 10, (4, 5, 0), 35),
                               ("collision", 2, (1, 1, 0), 27),
                               ("collision", 4, (0, 2, 2), 35)):
        front, _, _ = frontier(case, model, (1, 1, 1), 24)
        assert front[b]["success_num"] == wins
        maps = group_maps(case, model)
        assert success_count(maps, q) == wins
        anchors.append(f"{model}:B{b}:published_q{q}={wins}/35; cost_min_q{front[b]['q']}:cost{front[b]['cost']}")
    summary = summarize(rows, adaptive_rows, slow_checks, len(vectors) * 5, anchors)
    return rows, adaptive_rows, summary

def summarize(rows, adaptive_rows, slow_checks, brute_checks, anchors):
    feasible = [r for r in rows if r["feasible"]]
    for r in feasible:
        # Feasible weighted allocations are a subset of unweighted allocations.
        assert r["success_num"] == r["unweighted_success_num"]
        assert r["cost"] <= r["unweighted_cost"]
    positive = [r for r in feasible if r["cost"] < r["unweighted_cost"]]
    infeasible = [r for r in rows if not r["feasible"]]
    max_row = max(positive, key=lambda r: (r["unweighted_cost"] - r["cost"], -r["case"], -r["budget"])) if positive else None
    max_saving = max_row["unweighted_cost"] - max_row["cost"] if max_row else 0
    adaptive_positive = [r for r in adaptive_rows if r["adaptive_num"] > r["collision_num"]]
    max_arow = None
    max_again = Fraction(0)
    for r in adaptive_positive:
        gain = Fraction(r["adaptive_num"] - r["collision_num"], CASES[0]["N"])
        if gain > max_again:
            max_again, max_arow = gain, r
    def row_example(r):
        if r is None:
            return None
        case = CASES[r["case"]]
        vectors = list(product(WEIGHT_VALUES, repeat=len(case["r"])))
        return {"case": case["name"], "model": MODELS[r["model"]],
                "weights": vectors[r["weights"]], "budget": r["budget"],
                "weighted_q": r["q"][:len(case["r"])],
                "unweighted_q": r["unweighted_q"][:len(case["r"])],
                "weighted_cost": r["cost"], "unweighted_cost_rescored": r["unweighted_cost"],
                "equal_success": f"{r['success_num']}/{case['N']}",
                "weighted_cost_saving": r["unweighted_cost"] - r["cost"]}
    aexample = None
    if max_arow is not None:
        vectors = list(product(WEIGHT_VALUES, repeat=3))
        aexample = {"case": CASES[0]["name"], "weights": vectors[max_arow["weights"]],
                    "budget": max_arow["budget"],
                    "adaptive_success": f"{max_arow['adaptive_num']}/35",
                    "nonadaptive_collision_success": f"{max_arow['collision_num']}/35"}
    return {
        "schema": "t2389-summary-v1",
        "cases": CASES,
        "weight_values": WEIGHT_VALUES,
        "models": MODELS,
        "budgets": list(range(25)),
        "packing": {
            "allocation_order": "case, model, weight vector, budget",
            "allocation_row": "uint8 cost, four uint8 q entries (255 padding), uint16 exact success numerator",
            "adaptive_order": "weight vector, budget for M3_5_7_11_N35 only",
            "adaptive_row": "uint16 exact adaptive success numerator; all comparison fields recomputed"
        },
        "adaptive_game_tree_case": CASES[0]["name"],
        "allocation_rows": len(rows),
        "adaptive_game_tree_rows": len(adaptive_rows),
        "independent_slow_allocation_checks": slow_checks,
        "independent_bruteforce_adaptive_checks": brute_checks,
        "r60_anchors": anchors,
        "allocation_switches": sum(r["switch"] for r in rows),
        "unweighted_allocation_feasible_rows": len(feasible),
        "unweighted_allocation_infeasible_rows": len(infeasible),
        "equal_success_when_unweighted_feasible": True,
        "positive_unweighted_cost_regret_rows": len(positive),
        "max_unweighted_cost_regret": max_saving,
        "max_unweighted_cost_regret_example": row_example(max_row),
        "adaptive_strict_gain_rows": len(adaptive_positive),
        "max_adaptive_gain_over_collision_allocation": str(max_again),
        "max_adaptive_gain_example": aexample,
        "adaptive_strict_gain_over_bsgs_rows": sum(r["adaptive_num"] > r["bsgs_num"] for r in adaptive_rows),
        "all_results_exact_rational": True,
        "no_wall_clock_or_asymptotic_speedup_claim": True,
    }

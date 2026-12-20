#!/usr/bin/env python3
"""Compute every T-2402 exact composite-order cell and policy witness."""
from fractions import Fraction
from exact import (ORDERS, adaptive_dp, bfs_with_states, candidates, collision_mask,
                   distributions, exact_opt, extract_optimal_policy, max_prime_factor,
                   prime_factors, replay_policy, shoup_k, terminal_opt, top_k)

T5_CASES = ((16, False), (16, True), (20, False))

def compute():
    cells = []
    t5 = []
    policies = {}
    for n in ORDERS:
        for allow_neg in (False, True):
            depth = 4
            counts, masks, levels = bfs_with_states(n, depth, allow_neg)
            for dist_name, weights in distributions(n).items():
                adaptive_values = adaptive_dp(n, weights, depth, allow_neg)
                for t in range(depth + 1):
                    optimum = terminal_opt(weights, levels[t], n)
                    adaptive = adaptive_values[t]
                    assert adaptive >= optimum
                    K = shoup_k(t)
                    global_top = top_k(weights, K)
                    global_min_entropy = min(Fraction(1), K * max(weights))
                    assert optimum <= global_top <= global_min_entropy
                    coset_checks = []
                    for p in prime_factors(n):
                        m = n // p
                        fibers = [[weights[c + m * y] for y in range(p)] for c in range(m)]
                        coset_top = sum((top_k(fiber, K) for fiber in fibers), Fraction(0))
                        coset_min_entropy = K * sum((max(fiber) for fiber in fibers), Fraction(0))
                        assert optimum <= coset_top <= coset_min_entropy
                        coset_checks.append({"p": p, "top": str(coset_top), "bound": str(coset_min_entropy)})
                    if dist_name == "uniform":
                        shoup_bound = min(Fraction(1), Fraction(K, max_prime_factor(n)))
                        assert optimum <= shoup_bound
                    else:
                        shoup_bound = None
                    cells.append({
                        "N": n, "model": "B" if allow_neg else "A", "distribution": dist_name,
                        "T": t, "opt": str(optimum), "adaptive": str(adaptive),
                        "shoup_bound": str(shoup_bound),
                        "coset_checks": coset_checks,
                    })
    # Independent T=5 ceilings and replayable constructive adaptive policies.
    for n, allow_neg in T5_CASES:
        _, _, levels = bfs_with_states(n, 5, allow_neg)
        weights = distributions(n)["uniform"]
        nonadaptive = terminal_opt(weights, levels[5], n)
        best_state = max(levels[5], key=lambda state: terminal_opt(weights, [state], n))
        values, full_policy = adaptive_dp(n, weights, 5, allow_neg, return_policy=True)
        adaptive = values[5]
        policy = extract_optimal_policy(n, weights, 5, allow_neg, full_policy)
        assert replay_policy(n, weights, 5, allow_neg, policy) == adaptive
        assert adaptive > nonadaptive
        key = f"Z{n}_Model{'B' if allow_neg else 'A'}"
        t5.append({"N": n, "model": "B" if allow_neg else "A",
                   "nonadaptive": str(nonadaptive), "adaptive": str(adaptive),
                   "gain": str(adaptive - nonadaptive),
                   "nonadaptive_forms": sorted(best_state),
                   "policy_states": len(policy)})
        policies[key] = [
            {"forms": sorted(forms), "remaining": remaining, "alive": f"{alive:x}",
             "choice": choice[0] if isinstance(choice, tuple) else choice}
            for (forms, remaining, alive), choice in sorted(policy.items(), key=lambda item: (item[0][1], item[0][2], sorted(item[0][0])))
        ]
    summary = summarize(cells, t5, policies)
    return {"cells": cells, "t5": t5, "summary": summary}, policies

def summarize(cells, t5, policies):
    uniform = [c for c in cells if c["distribution"] == "uniform"]
    even_ab = []
    for n in ORDERS:
        if n % 2:
            continue
        for t in (1, 2, 3):
            a = next(c for c in uniform if c["N"] == n and c["model"] == "A" and c["T"] == t)
            b = next(c for c in uniform if c["N"] == n and c["model"] == "B" and c["T"] == t)
            if Fraction(b["opt"]) > Fraction(a["opt"]):
                even_ab.append({"N": n, "T": t, "A": a["opt"], "B": b["opt"],
                                "gain": str(Fraction(b["opt"]) - Fraction(a["opt"]))})
    surges = []
    for n in (16, 20):
        for model in ("A", "B"):
            c = next(c for c in uniform if c["N"] == n and c["model"] == model and c["T"] == 4)
            assert Fraction(c["opt"]) * n > 12
            surges.append({"N": n, "model": model, "opt": c["opt"], "adaptive": c["adaptive"]})
    return {
        "schema": "t2402-exact-summary-v1",
        "exact_cells": len(cells),
        "shoup_uniform_checks": len(uniform),
        "nonuniform_coset_checks": sum(len(c["coset_checks"]) for c in cells),
        "full_adaptive_dp_cells": len(cells),
        "model_B_uniform_gains_even_orders": even_ab,
        "T4_surges_over_12": surges,
        "T5_cases": t5,
        "adaptive_policy_states": {key: len(value) for key, value in policies.items()},
        "all_checks_pass": True,
        "no_o_sqrt_or_wall_clock_claim": True,
    }

if __name__ == "__main__":
    import json
    result, policies = compute()
    print(json.dumps(result["summary"], indent=2))

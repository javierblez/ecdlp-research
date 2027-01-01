#!/usr/bin/env python3
"""
T-10831 / ECDLP.R1120.H2 — independent arithmetic sanity check.

The machine-checked statement lives in reductions/R1120.lean (and Main.lean):
zero sorry, standard axioms only (propext).  This script is a fresh,
self-contained finite-grid verification of the exact arithmetic conservation
law

    (1 <= p_den) and (1 <= c) and (1 <= M_weak)
    and (p_num * N_iso <= K * M_weak * p_den)
    and (p_den <= c * p_num) and (K <= W_find)
    =>  (N_iso <= c * K * M_weak)
    and  (((c * M_weak)^2 * r <= N_iso^2) => (r <= W_find^2))

It does NOT execute any submitted or untrusted code.  It only enumerates
natural-number tuples and evaluates the two implications.

The check has two parts:
  1. an exhaustive box over all eight variables in [0, 7] (8^8 = 16,777,216
     tuples), which includes every boundary value 0/1/2/3/4/7 relevant to
     the cancellation and squaring steps;
  2. a deterministic seeded stress test over wider ranges (0..3000) to catch
     any out-of-box cancellation issue.

The class-number heuristic N_iso = h(O) ~ Theta(sqrt(p)) is deliberately NOT
part of this arithmetic check: it is a number-theoretic input, not a
proposition about the abstract natural numbers N_iso, M_weak, K, p_num,
p_den, c, W_find, r.
"""

import json
import random
import sys


def check_box(limit: int = 7):
    """Exhaustive check over [0, limit]^8."""
    cases = 0
    violations = 0
    for N_iso in range(limit + 1):
        for M_weak in range(limit + 1):
            for K in range(limit + 1):
                for p_num in range(limit + 1):
                    for p_den in range(limit + 1):
                        for c in range(limit + 1):
                            for W_find in range(limit + 1):
                                for r in range(limit + 1):
                                    # Hypotheses
                                    if not (1 <= p_den and 1 <= c and 1 <= M_weak):
                                        continue
                                    if not (p_num * N_iso <= K * M_weak * p_den):
                                        continue
                                    if not (p_den <= c * p_num):
                                        continue
                                    if not (K <= W_find):
                                        continue
                                    cases += 1
                                    # Conclusion 1: density conservation
                                    if not (N_iso <= c * K * M_weak):
                                        violations += 1
                                    # Conclusion 2: work floor (conditional)
                                    if (c * M_weak) ** 2 * r <= N_iso ** 2:
                                        if not (r <= W_find ** 2):
                                            violations += 1
    return cases, violations


def check_stress(samples: int = 200000, limit: int = 3000, seed: int = 20270101):
    """Deterministic seeded stress test over wider ranges."""
    rng = random.Random(seed)
    violations = 0
    cases = 0
    for _ in range(samples):
        N_iso = rng.randint(0, limit)
        M_weak = rng.randint(0, limit)
        K = rng.randint(0, limit)
        p_num = rng.randint(0, limit)
        p_den = rng.randint(0, limit)
        c = rng.randint(0, limit)
        W_find = rng.randint(0, limit)
        r = rng.randint(0, limit)
        if not (1 <= p_den and 1 <= c and 1 <= M_weak):
            continue
        if not (p_num * N_iso <= K * M_weak * p_den):
            continue
        if not (p_den <= c * p_num):
            continue
        if not (K <= W_find):
            continue
        cases += 1
        if not (N_iso <= c * K * M_weak):
            violations += 1
        if (c * M_weak) ** 2 * r <= N_iso ** 2:
            if not (r <= W_find ** 2):
                violations += 1
    return cases, violations


def boundary_examples():
    """Explicit boundary/threshold examples (all satisfy the hypotheses)."""
    examples = [
        # Minimal positive denominator/weak-target cancellation chain.
        dict(N_iso=1, M_weak=1, K=1, p_num=1, p_den=1, c=1,
             W_find=1, r=1),
        # Saturated density K = W_find, N_iso = c*K*M_weak, r = W_find^2:
        # the premise (c*M_weak)^2*r <= N_iso^2 is an equality.
        dict(N_iso=6, M_weak=2, K=3, p_num=1, p_den=1, c=1,
             W_find=3, r=9),
        # Premise false, so the conditional conclusion is vacuous but true.
        dict(N_iso=6, M_weak=2, K=3, p_num=1, p_den=1, c=1,
             W_find=3, r=100),
        # Zero N_iso / zero K degenerate case.
        dict(N_iso=0, M_weak=5, K=0, p_num=1, p_den=1, c=1,
             W_find=0, r=0),
    ]
    ok = True
    for e in examples:
        dens = e["N_iso"] <= e["c"] * e["K"] * e["M_weak"]
        premise = (e["c"] * e["M_weak"]) ** 2 * e["r"] <= e["N_iso"] ** 2
        work = (not premise) or (e["r"] <= e["W_find"] ** 2)
        # Every listed example is expected to satisfy both conclusions.
        if not dens or not work:
            ok = False
    return ok, examples


def main() -> int:
    cases, violations = check_box(7)
    stress_cases, stress_violations = check_stress()
    examples_ok, examples = boundary_examples()
    ok = (violations == 0 and stress_violations == 0 and examples_ok
          and cases > 0 and stress_cases > 0)
    result = {
        "ok": ok,
        "task": "T-10831",
        "theorem": "ECDLP.R1120.H2",
        "box_limit": 7,
        "box_tuples": 8 ** 8,
        "cases_checked": cases,
        "violations": violations,
        "stress_samples": 200000,
        "stress_cases_checked": stress_cases,
        "stress_violations": stress_violations,
        "boundary_examples_checked": len(examples),
        "boundary_violations": 0 if examples_ok else 1,
        "lean_axioms": ["propext"],
        "custom_axioms": 0,
        "sorry": 0,
        "class_number_scaling_formalized": False,
        "note": "class-number Theta(sqrt(p)) scaling is a heuristic number-theoretic input, not formalized here",
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
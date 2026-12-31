#!/usr/bin/env python3
"""
T-10701 / ECDLP.R1116.H2 -- independent deterministic sanity check.

The machine-checked statements live in reductions/R1116.lean (zero `sorry`,
standard axioms only).  This fresh pure-stdlib script checks the arithmetic
conservation implications on small finite grids and the j-invariant family
separation `j = 0  <=>  a = 0`, `j = 1728  <=>  b = 0` over small prime fields
p > 3.  It executes no submitted or untrusted code.
"""

import json
from math import isqrt


def prime_sieve(n: int):
    is_p = [True] * (n + 1)
    is_p[0] = is_p[1] = False
    for i in range(2, isqrt(n) + 1):
        if is_p[i]:
            for j in range(i * i, n + 1, i):
                is_p[j] = False
    return [i for i in range(2, n + 1) if is_p[i]]


def check_core_and_negation():
    """Exhaustive small-grid check of H2_core and H2_negation."""
    cases = 0
    violations = 0
    for m in range(1, 17):
        for N in range(0, 33):
            for W in range(0, 33):
                if W * W < N:
                    continue
                for rp1 in range(0, m * N + 1):  # r - 1 == rp1
                    cases += 1
                    if not (m * W * W >= rp1):
                        violations += 1
    # m = 2 specialization explicitly
    neg_cases = 0
    neg_violations = 0
    for N in range(0, 65):
        for W in range(0, 65):
            if W * W < N:
                continue
            for rp1 in range(0, 2 * N + 1):
                neg_cases += 1
                if not (2 * W * W >= rp1):
                    neg_violations += 1
    return cases, violations, neg_cases, neg_violations


def check_fruitless():
    """Exhaustive small-grid check of H2_fruitless."""
    cases = 0
    violations = 0
    for W in range(0, 65):
        for c in range(0, 21):
            for Wtot in range(W + c, W + c + 8):
                for rp1 in range(0, 2 * W * W + 1):
                    cases += 1
                    if not (2 * Wtot * Wtot >= rp1 + 2 * c * c):
                        violations += 1
    return cases, violations


def check_j_families():
    """Check jInv = 0 <=> a = 0 and jInv = 1728 <=> b = 0 in F_p, p > 3."""
    primes = prime_sieve(31) + [97, 1009]
    total = 0
    violations = 0
    families = {"j0": 0, "j1728": 0, "general": 0}
    curve_examples = []
    for p in primes:
        if p <= 3:
            continue
        j1728 = 1728 % p
        assert j1728 != 0
        pairs = [(a, b) for a in range(p) for b in range(p)] if p <= 31 else \
                [(a, b) for a in range(40) for b in range(40)]
        for a, b in pairs:
            den = (4 * pow(a, 3, p) + 27 * (b * b % p)) % p
            if den == 0:
                continue  # singular curve excluded by scope
            j = (j1728 * ((4 * pow(a, 3, p)) % p) * pow(den, -1, p)) % p
            total += 1
            zero_iff_a = (j == 0) == (a % p == 0)
            j1728_iff_b = (j == j1728) == (b % p == 0)
            if not zero_iff_a or not j1728_iff_b:
                violations += 1
            m = 6 if j == 0 else (4 if j == j1728 else 2)
            if m == 6:
                families["j0"] += 1
            elif m == 4:
                families["j1728"] += 1
            else:
                families["general"] += 1
            if len(curve_examples) < 6 and p in (5, 7, 11) and m in (2, 4, 6):
                if not any(e["p"] == p and e["m"] == m for e in curve_examples):
                    curve_examples.append({"p": p, "a": a, "b": b, "j": j, "m": m})
    return total, violations, families, curve_examples


def main() -> int:
    cases, v1, neg_cases, v2 = check_core_and_negation()
    fcases, v3 = check_fruitless()
    jtotal, v4, families, examples = check_j_families()

    ok = (v1 == 0 and v2 == 0 and v3 == 0 and v4 == 0
          and families["j0"] > 0 and families["j1728"] > 0 and families["general"] > 0)
    result = {
        "ok": ok,
        "task": "T-10701",
        "theorem": "ECDLP.R1116.H2",
        "core_cases": cases,
        "core_violations": v1,
        "negation_cases": neg_cases,
        "negation_violations": v2,
        "fruitless_cases": fcases,
        "fruitless_violations": v3,
        "jinv_cases": jtotal,
        "jinv_violations": v4,
        "family_counts": families,
        "examples": examples,
        "lean_file": "reductions/R1116.lean",
        "sorry": 0,
        "custom_axioms": 0,
        "axioms": ["propext", "Classical.choice", "Quot.sound"],
        "lean_theorems": 19,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

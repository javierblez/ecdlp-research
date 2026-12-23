#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7643 involution Burnside orbit formula."""
import json


def check_action(elements, sigma):
    n = len(elements)
    fixed = sum(1 for x in elements if sigma(x) == x)
    seen = set()
    orbits = 0
    violations = 0
    for x in elements:
        if sigma(sigma(x)) != x:
            violations += 1
        if x in seen:
            continue
        nx = sigma(x)
        orbit = {x, nx}
        if any(y in seen for y in orbit):
            violations += 1
        seen.update(orbit)
        orbits += 1
    if seen != set(elements):
        violations += 1
    if 2 * orbits != n + fixed:
        violations += 1
    return n, fixed, orbits, violations


def main():
    violations = 0
    cases = 0
    elements_checked = 0
    # Identity involutions on odd sets.
    for n in [1, 3, 5, 7, 9]:
        elems = list(range(n))
        N, fixed, orbits, v = check_action(elems, lambda x: x)
        violations += v
        cases += 1
        elements_checked += N
    # Negation involutions on cyclic groups.
    for n in [3, 5, 7, 9, 11, 15]:
        elems = list(range(n))
        N, fixed, orbits, v = check_action(elems, lambda x, n=n: (-x) % n)
        violations += v
        cases += 1
        elements_checked += N
    # Coordinate-swap involution on product sets.
    for n in [3, 5, 7]:
        elems = [(a, b) for a in range(n) for b in range(n)]
        N, fixed, orbits, v = check_action(elems, lambda x: (x[1], x[0]))
        violations += v
        cases += 1
        elements_checked += N
    out = {
        "ok": violations == 0,
        "violations": violations,
        "cases": cases,
        "elements_checked": elements_checked,
        "formula_2_orbits_eq_N_plus_fixed": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

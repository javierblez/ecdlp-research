#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7640 order-three permutation orbit count."""
import json


def check_action(elements, sigma):
    n = len(elements)
    fixed = sum(1 for x in elements if sigma(x) == x)
    # check sigma^3 = id and orbit decomposition
    seen = set()
    orbits = 0
    violations = 0
    for x in elements:
        if sigma(sigma(sigma(x))) != x:
            violations += 1
        if x in seen:
            continue
        orbit = []
        cur = x
        for _ in range(3):
            orbit.append(cur)
            cur = sigma(cur)
        if cur != x:
            violations += 1
        uniq = set(orbit)
        if len(uniq) not in (1, 3):
            violations += 1
        if any((y in seen) for y in uniq):
            violations += 1
        seen.update(uniq)
        orbits += 1
    if seen != set(elements):
        violations += 1
    if 3 * orbits != n + 2 * fixed:
        violations += 1
    return n, fixed, orbits, violations


def main():
    violations = 0
    cases = 0
    cyclic_cases = 0
    product_cases = 0
    elements_checked = 0
    for n, beta in [(7, 2), (13, 3), (19, 7), (31, 5), (37, 10)]:
        elems = list(range(n))
        N, fixed, orbits, v = check_action(elems, lambda x, n=n, beta=beta: (beta * x) % n)
        violations += v
        cases += 1
        cyclic_cases += 1
        elements_checked += N
        if orbits != (N + 2 * fixed) // 3:
            violations += 1
    for n, beta in [(7, 2), (13, 3)]:
        elems = [(a, b) for a in range(n) for b in range(n)]
        N, fixed, orbits, v = check_action(
            elems, lambda x, n=n, beta=beta: ((beta * x[0]) % n, (beta * x[1]) % n)
        )
        violations += v
        cases += 1
        product_cases += 1
        elements_checked += N
    out = {
        "ok": violations == 0,
        "violations": violations,
        "cases": cases,
        "cyclic_cases": cyclic_cases,
        "product_cases": product_cases,
        "elements_checked": elements_checked,
        "formula_3_orbits_eq_N_plus_2_fixed": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

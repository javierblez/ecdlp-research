#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7641 prime-order permutation orbit count."""
import json


def check_action(elements, sigma, p):
    n = len(elements)
    fixed = sum(1 for x in elements if sigma(x) == x)
    seen = set()
    orbits = 0
    violations = 0
    for x in elements:
        cur = x
        for _ in range(p):
            cur = sigma(cur)
        if cur != x:
            violations += 1
        if x in seen:
            continue
        orbit = []
        cur = x
        for _ in range(p):
            orbit.append(cur)
            cur = sigma(cur)
        uniq = set(orbit)
        if len(uniq) not in (1, p):
            violations += 1
        if any(y in seen for y in uniq):
            violations += 1
        seen.update(uniq)
        orbits += 1
    if seen != set(elements):
        violations += 1
    if p * orbits != n + (p - 1) * fixed:
        violations += 1
    return n, fixed, orbits, violations


def main():
    # (p, modulus m, beta) with m prime, beta of exact order p in Z/m.
    cyclic = [(2, 5, 4), (3, 7, 2), (5, 11, 3), (7, 29, 7), (5, 31, 2)]
    violations = 0
    cases = 0
    cyclic_cases = 0
    product_cases = 0
    elements_checked = 0
    for p, m, beta in cyclic:
        if pow(beta, p, m) != 1:
            violations += 1
        elems = list(range(m))
        N, fixed, orbits, v = check_action(elems, lambda x, m=m, beta=beta: (beta * x) % m, p)
        violations += v
        cases += 1
        cyclic_cases += 1
        elements_checked += N
    for p, m, beta in [(3, 7, 2), (5, 11, 3)]:
        elems = [(a, b) for a in range(m) for b in range(m)]
        N, fixed, orbits, v = check_action(
            elems, lambda x, m=m, beta=beta: ((beta * x[0]) % m, (beta * x[1]) % m), p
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
        "formula_p_orbits_eq_N_plus_p_minus_1_fixed": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

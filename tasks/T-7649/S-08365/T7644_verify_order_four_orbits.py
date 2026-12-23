#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7644 exact-order-four permutation orbit formula."""
import json


def check_action(elements, sigma):
    n = len(elements)
    fixed1 = sum(1 for x in elements if sigma(x) == x)
    s2 = lambda x: sigma(sigma(x))
    fixed2 = sum(1 for x in elements if s2(x) == x)
    seen = set()
    orbits = 0
    violations = 0
    for x in elements:
        if s2(s2(x)) != x:
            violations += 1
        if x in seen:
            continue
        orbit = []
        cur = x
        for _ in range(4):
            orbit.append(cur)
            cur = sigma(cur)
        if cur != x:
            violations += 1
        uniq = set(orbit)
        if len(uniq) not in (1, 2, 4):
            violations += 1
        if fixed2 == 0 and len(uniq) == 2:
            violations += 1
        if any((y in seen) for y in uniq):
            violations += 1
        seen.update(uniq)
        orbits += 1
    if seen != set(elements):
        violations += 1
    if 4 * orbits != n + 2 * fixed1 + fixed2:
        violations += 1
    return n, fixed1, fixed2, orbits, violations


def main():
    # (modulus, beta) with beta of exact order 4 modulo prime modulus.
    cyclic = [(5, 2), (13, 5), (17, 4), (29, 12), (37, 6)]
    violations = 0
    cases = 0
    cyclic_cases = 0
    product_cases = 0
    elements_checked = 0
    for m, beta in cyclic:
        if pow(beta, 4, m) != 1 or pow(beta, 2, m) == 1:
            violations += 1
        elems = list(range(m))
        N, f1, f2, orbits, v = check_action(elems, lambda x, m=m, beta=beta: (beta * x) % m)
        violations += v
        cases += 1
        cyclic_cases += 1
        elements_checked += N
    for m, beta in [(5, 2), (13, 5)]:
        elems = [(a, b) for a in range(m) for b in range(m)]
        N, f1, f2, orbits, v = check_action(
            elems, lambda x, m=m, beta=beta: ((beta * x[0]) % m, (beta * x[1]) % m)
        )
        violations += v
        cases += 1
        product_cases += 1
        elements_checked += N
    # A pure 4-cycle on 4 points, and a 4-cycle times a fixed point.
    for elems, sigma in [
        (list(range(4)), lambda x: (x + 1) % 4),
        (list(range(8)), lambda x: (x + 1) % 4 if x < 4 else x),
    ]:
        N, f1, f2, orbits, v = check_action(elems, sigma)
        violations += v
        cases += 1
        elements_checked += N
    out = {
        "ok": violations == 0,
        "violations": violations,
        "cases": cases,
        "cyclic_cases": cyclic_cases,
        "product_cases": product_cases,
        "elements_checked": elements_checked,
        "formula_4_orbits_eq_N_plus_2_fixed1_plus_fixed2": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib verifier for exact-order-six permutation orbit formula."""
import json


def check_action(elements, sigma):
    n = len(elements)
    fixed = {}
    for k in (1, 2, 3):
        fixed[k] = 0
        for x in elements:
            cur = x
            for _ in range(k):
                cur = sigma(cur)
            if cur == x:
                fixed[k] += 1
    seen = set()
    orbits = 0
    violations = 0
    for x in elements:
        cur = x
        for _ in range(6):
            cur = sigma(cur)
        if cur != x:
            violations += 1
        if x in seen:
            continue
        orbit = []
        cur = x
        for _ in range(6):
            orbit.append(cur)
            cur = sigma(cur)
        if cur != x:
            violations += 1
        uniq = set(orbit)
        if len(uniq) not in (1, 2, 3, 6):
            violations += 1
        if len(uniq) == 3:
            # element fixed by sigma^3 but not sigma
            if sigma(sigma(sigma(x))) != x or sigma(x) == x:
                violations += 1
        if len(uniq) == 2:
            if sigma(sigma(x)) != x or sigma(x) == x:
                violations += 1
        if any((y in seen) for y in uniq):
            violations += 1
        seen.update(uniq)
        orbits += 1
    if seen != set(elements):
        violations += 1
    if 6 * orbits != n + 2 * fixed[1] + 2 * fixed[2] + fixed[3]:
        violations += 1
    return n, fixed[1], fixed[2], fixed[3], orbits, violations


def order6_root(m):
    for g in range(2, m):
        beta = pow(g, (m - 1) // 6, m)
        if pow(beta, 6, m) == 1 and pow(beta, 2, m) != 1 and pow(beta, 3, m) != 1:
            return beta
    raise RuntimeError("no order-6 element")


def main():
    violations = 0
    cases = 0
    cyclic_cases = 0
    product_cases = 0
    elements_checked = 0
    for m in [7, 13, 19, 31, 37]:
        beta = order6_root(m)
        elems = list(range(m))
        N, f1, f2, f3, orbits, v = check_action(elems, lambda x, m=m, beta=beta: (beta * x) % m)
        violations += v
        cases += 1
        cyclic_cases += 1
        elements_checked += N
    for m in [7, 13]:
        beta = order6_root(m)
        elems = [(a, b) for a in range(m) for b in range(m)]
        N, f1, f2, f3, orbits, v = check_action(
            elems, lambda x, m=m, beta=beta: ((beta * x[0]) % m, (beta * x[1]) % m)
        )
        violations += v
        cases += 1
        product_cases += 1
        elements_checked += N
    explicit = [
        (list(range(6)), lambda x: (x + 1) % 6),
        (list(range(10)), lambda x: (x + 1) % 6 if x < 6 else x),
    ]
    # 3-cycle on 0..2 plus 6-cycle on 3..8
    def mixed(x):
        if x < 3:
            return (x + 1) % 3
        return 3 + ((x - 3 + 1) % 6)
    explicit.append((list(range(9)), mixed))
    for elems, sigma in explicit:
        N, f1, f2, f3, orbits, v = check_action(elems, sigma)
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
        "formula_6_orbits_eq_N_plus_2n1_plus_2n2_plus_n3": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

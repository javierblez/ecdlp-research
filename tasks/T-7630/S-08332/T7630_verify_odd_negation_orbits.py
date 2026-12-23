#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7630 odd-order negation orbit count."""
import itertools
import json


def check_group(elements, neg, zero):
    n = len(elements)
    if n % 2 == 0 or n <= 1:
        return False, 0, 0
    seen = set()
    orbits = []
    for x in elements:
        if x in seen:
            continue
        nx = neg(x)
        if x == zero:
            orb = {x}
        else:
            orb = {x, nx}
        # verify involution and fixed-point property
        if neg(nx) != x or (nx == x and x != zero):
            return False, 0, 0
        if any(e in seen for e in orb):
            return False, 0, 0
        seen.update(orb)
        orbits.append(orb)
    if seen != set(elements):
        return False, 0, 0
    nonzero_two = all(
        len(orb) == 2 for orb in orbits if zero not in orb
    )
    ok = len(orbits) * 2 == n + 1 and nonzero_two
    return ok, len(orbits), n


def main():
    violations = 0
    cases = 0
    cyclic_cases = 0
    product_cases = 0
    elements_checked = 0
    for n in [3, 5, 7, 9, 11, 15, 21, 25, 27, 33, 35, 45, 49, 81]:
        elems = list(range(n))
        ok, orbits, count = check_group(elems, lambda x, n=n: (-x) % n, 0)
        cases += 1
        cyclic_cases += 1
        elements_checked += count
        if not ok or orbits != (n + 1) // 2:
            violations += 1
    for n1, n2 in [(3, 5), (3, 7), (5, 7), (3, 3), (5, 5), (3, 11), (7, 9)]:
        elems = list(itertools.product(range(n1), range(n2)))
        ok, orbits, count = check_group(
            elems,
            lambda x, n1=n1, n2=n2: ((-x[0]) % n1, (-x[1]) % n2),
            (0, 0),
        )
        cases += 1
        product_cases += 1
        elements_checked += count
        if not ok or orbits != (count + 1) // 2:
            violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "group_cases": cases,
        "cyclic_cases": cyclic_cases,
        "product_cases": product_cases,
        "elements_checked": elements_checked,
        "formula_orbits_eq_n_plus_1_over_2": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

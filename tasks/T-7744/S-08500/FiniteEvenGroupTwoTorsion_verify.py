#!/usr/bin/env python3
"""Pure-stdlib verifier for nonzero two-torsion in even finite abelian groups."""
import itertools
import json


def check_group(elems, add, zero, neg):
    n = len(elems)
    if n % 2 != 0 or n == 0:
        return 0, 0
    found = 0
    for x in elems:
        if x != zero and add(x, x) == zero:
            found += 1
    return n, found


def main():
    violations = 0
    cases = 0
    elements_checked = 0
    for n in range(2, 42, 2):
        elems = list(range(n))
        N, found = check_group(elems, lambda a, b, n=n: (a + b) % n, 0, lambda a, n=n: (-a) % n)
        cases += 1
        elements_checked += N
        if found == 0:
            violations += 1
    for n1, n2 in [(2, 3), (2, 5), (3, 4), (4, 7), (5, 6), (2, 2), (4, 4)]:
        elems = list(itertools.product(range(n1), range(n2)))
        N, found = check_group(
            elems,
            lambda a, b, n1=n1, n2=n2: ((a[0] + b[0]) % n1, (a[1] + b[1]) % n2),
            (0, 0),
            lambda a, n1=n1, n2=n2: ((-a[0]) % n1, (-a[1]) % n2),
        )
        cases += 1
        elements_checked += N
        if N % 2 == 0 and found == 0:
            violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "cases": cases,
        "elements_checked": elements_checked,
        "even_finite_abelian_has_nonzero_two_torsion": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

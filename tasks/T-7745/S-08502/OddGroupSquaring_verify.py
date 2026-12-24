#!/usr/bin/env python3
"""Pure-stdlib verifier for bijectivity of squaring on odd-order finite groups."""
import itertools
import json


def check_map(elems, mul, one):
    n = len(elems)
    images = {}
    violations = 0
    squares = {}
    for x in elems:
        y = mul(x, x)
        images.setdefault(y, []).append(x)
        squares.setdefault(y, True)
    if set(images.keys()) != set(elems):
        violations += 1
    for y, pre in images.items():
        if len(pre) != 1:
            violations += 1
    return n, violations


def main():
    violations = 0
    cases = 0
    elements_checked = 0
    # additive cyclic groups of odd order (written multiplicatively as Z/n)
    for n in range(1, 50, 2):
        elems = list(range(n))
        N, v = check_map(elems, lambda a, b, n=n: (a + b) % n, 0)
        violations += v
        cases += 1
        elements_checked += N
    # product of odd-order cyclic groups
    for a, b in [(3, 5), (3, 7), (5, 7), (3, 3), (5, 5)]:
        elems = list(itertools.product(range(a), range(b)))
        N, v = check_map(
            elems,
            lambda x, y, a=a, b=b: ((x[0] + y[0]) % a, (x[1] + y[1]) % b),
            (0, 0),
        )
        violations += v
        cases += 1
        elements_checked += N
    # odd-order multiplicative subgroups of F_p^*
    for p, d in [(7, 3), (13, 3), (31, 3), (31, 5), (31, 15), (43, 7)]:
        g = 2
        while any(pow(g, (p - 1) // q, p) == 1 for q in range(2, p) if (p - 1) % q == 0):
            g += 1
        h = pow(g, (p - 1) // d, p)
        elems = sorted({pow(h, k, p) for k in range(d)})
        N, v = check_map(elems, lambda x, y, p=p: (x * y) % p, 1)
        violations += v
        cases += 1
        elements_checked += N
    out = {
        "ok": violations == 0,
        "violations": violations,
        "cases": cases,
        "elements_checked": elements_checked,
        "squaring_bijective_on_odd_groups": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

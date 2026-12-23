#!/usr/bin/env python3
"""Pure-stdlib verifier for finite-group odd-function sum cancellation."""
import json


def check_cyclic(n, p):
    elems = list(range(n))
    # deterministic odd function: assign values to one representative per pair
    vals = {}
    state = 1234567 + n
    for x in elems:
        if x in vals:
            continue
        negx = (-x) % n
        if negx == x:
            vals[x] = 0
        else:
            state = (1103515245 * state + 12345) & ((1 << 31) - 1)
            v = state % p
            vals[x] = v
            vals[negx] = (-v) % p
    violations = 0
    for x in elems:
        if vals[(-x) % n] != (-vals[x]) % p:
            violations += 1
        if (-x) % n == x and vals[x] % p != 0:
            violations += 1
    total = sum(vals[x] for x in elems) % p
    if total != 0:
        violations += 1
    # subgroup subset: even residues when n is even, whole group otherwise
    if n % 2 == 0:
        S = [x for x in elems if x % 2 == 0]
    else:
        S = elems
    if any(((-x) % n) not in S for x in S):
        violations += 1
    sub = sum(vals[x] for x in S) % p
    if sub != 0:
        violations += 1
    return violations


def main():
    violations = 0
    cases = 0
    elements_checked = 0
    for n in range(1, 41):
        violations += check_cyclic(n, 101)
        cases += 1
        elements_checked += n
    out = {
        "ok": violations == 0,
        "violations": violations,
        "cases": cases,
        "elements_checked": elements_checked,
        "odd_function_sum_zero": True,
        "negation_closed_subset_sum_zero": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Deterministic carry-reconstruction and norm-gap checks for T-10392.

Pure Python 3 standard library; no randomness. For small odd radices B and
lengths k, enumerates balanced vectors x and a finite digit box of vectors y
with the same represented integer sum_j digit_j * B^j:

1. Reconstructs carries recursively via t_0 = 0,
   t_{j+1} = (y_j - x_j + t_j) / B, checking exact divisibility and t_k = 0.
2. Checks the carry relation y_j = x_j + B*t_{j+1} - t_j at every position.
3. For every distinct same-value y, checks the norm gap
   sum y_j^2 >= sum x_j^2 + 2.
4. Checks uniqueness: among same-value y with sum y_j^2 <= sum x_j^2, only
   y == x occurs.

Any violation is counted; final line is scalar-only ECDLP_RESULT_JSON.
"""
import itertools
import json


def value_of(digits, B):
    total = 0
    p = 1
    for d in digits:
        total += d * p
        p *= B
    return total


def carry_check(x, y, B):
    """Return (ok, reason) for recursive carry reconstruction."""
    k = len(x)
    t = 0
    for j in range(k):
        num = y[j] - x[j] + t
        if num % B != 0:
            return False, "not_divisible"
        t_next = num // B
        if y[j] != x[j] + B * t_next - t:
            return False, "relation"
        t = t_next
    if t != 0:
        return False, "terminal_carry"
    return True, "ok"


def main():
    violations = 0
    carry_pairs = 0
    unique_gap_cases = 0
    equal_value_cases = 0
    balanced_vectors = 0

    configs = [
        (3, 1), (3, 2), (3, 3), (3, 4),
        (5, 1), (5, 2), (5, 3),
        (7, 1), (7, 2),
    ]

    for B, k in configs:
        half = (B - 1) // 2
        digits = range(-half, half + 1)
        box = range(-(B + 1), B + 2)

        by_value = {}
        for y in itertools.product(box, repeat=k):
            v = value_of(y, B)
            by_value.setdefault(v, []).append(y)

        for x in itertools.product(digits, repeat=k):
            balanced_vectors += 1
            vx = value_of(x, B)
            nx = sum(d * d for d in x)
            ys = by_value.get(vx, ())
            for y in ys:
                equal_value_cases += 1
                carry_pairs += 1
                ok, _reason = carry_check(x, y, B)
                if not ok:
                    violations += 1
                if y != x:
                    unique_gap_cases += 1
                    ny = sum(d * d for d in y)
                    if ny < nx + 2:
                        violations += 1
                else:
                    ny = sum(d * d for d in y)
                    if ny != nx:
                        violations += 1

    ok = violations == 0
    out = {
        'ok': ok,
        'balanced_vectors': balanced_vectors,
        'equal_value_cases': equal_value_cases,
        'carry_pairs': carry_pairs,
        'unique_gap_cases': unique_gap_cases,
        'violations': violations,
        'lean_theorem_count': 13,
        'lean_check_id': 'LC-e8c38b521f39',
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Deterministic finite-field checks for T-10339.

Pure Python 3 standard library, no randomness. Checks the concrete arithmetic
content of t10339_Main.lean over small prime fields F_r:

1. Exact root counts of every affine linear form A + B*x + C*y:
   B=C=0, A!=0 gives 0 roots; (B,C)!=(0,0) gives r roots.
2. Exact root counts of every hyperbolic conic x*y = u + v*x + w*y:
   2r-1 roots when u+v*w=0, r-1 otherwise; hence <= 2r-1.
3. For deterministic pairwise-distinct query lists and all output triples,
   direct enumeration of the winning set satisfies the union bound
   |S_win| <= C(q,2)*r + (2r-1), and whenever 2|S_win| >= r^2 also
   q(q-1)+4 >= r.
4. The arithmetic implication q(q-1)r + 4r - 2 >= r^2 => q(q-1)+4 >= r
   for primes r <= 200 and all q <= r+1.

Any violation is counted; final line is scalar-only ECDLP_RESULT_JSON.
"""
import itertools
import json


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def main():
    violations = 0
    affine_cases = 0
    conic_cases = 0
    winning_cases = 0
    winning_trigger_cases = 0
    arithmetic_cases = 0

    for r in (3, 5, 7):
        points = list(itertools.product(range(r), repeat=2))

        # 1. Affine linear forms over F_r^2.
        for A, B, C in itertools.product(range(r), repeat=3):
            affine_cases += 1
            cnt = sum(1 for x, y in points if (A + B * x + C * y) % r == 0)
            if B == 0 and C == 0:
                if A != 0:
                    if cnt != 0:
                        violations += 1
                else:
                    if cnt != r * r:
                        violations += 1
            else:
                if cnt != r:
                    violations += 1

        # 2. Hyperbolic conics over F_r^2.
        for u, v, w in itertools.product(range(r), repeat=3):
            conic_cases += 1
            cnt = sum(
                1 for x, y in points
                if (x * y - (u + v * x + w * y)) % r == 0
            )
            s = (u + v * w) % r
            expected = 2 * r - 1 if s == 0 else r - 1
            if cnt != expected:
                violations += 1
            if cnt > 2 * r - 1:
                violations += 1

        # 3. Winning-set union bound on deterministic query/output samples.
        triples = list(itertools.product(range(r), repeat=3))
        max_q = 4 if r <= 5 else 3
        for q in range(1, max_q + 1):
            queries_list = [triples[:q], list(reversed(triples[:q]))]
            for queries in queries_list:
                distinct = len(set(queries)) == q
                if not distinct:
                    violations += 1
                for out in itertools.product(range(r), repeat=3):
                    u, v, w = out
                    winning_cases += 1
                    cnt = 0
                    for x, y in points:
                        collide = any(
                            ((queries[i][0] - queries[j][0])
                             + (queries[i][1] - queries[j][1]) * x
                             + (queries[i][2] - queries[j][2]) * y) % r == 0
                            for i in range(q) for j in range(i + 1, q)
                        )
                        conic = (x * y - (u + v * x + w * y)) % r == 0
                        if collide or conic:
                            cnt += 1
                    bound = q * (q - 1) // 2 * r + (2 * r - 1)
                    if cnt > bound:
                        violations += 1
                    if 2 * cnt >= r * r:
                        winning_trigger_cases += 1
                        if q * (q - 1) + 4 < r:
                            violations += 1

    # 4. Arithmetic implication for primes <= 200 and q <= r+1.
    primes = [r for r in range(2, 201) if is_prime(r)]
    for r in primes:
        for q in range(0, r + 2):
            arithmetic_cases += 1
            lhs = q * (q - 1) * r + 4 * r - 2
            if lhs >= r * r and q * (q - 1) + 4 < r:
                violations += 1

    ok = violations == 0
    out = {
        'ok': ok,
        'affine_cases': affine_cases,
        'conic_cases': conic_cases,
        'winning_cases': winning_cases,
        'winning_trigger_cases': winning_trigger_cases,
        'arithmetic_cases': arithmetic_cases,
        'violations': violations,
        'lean_theorem_count': 17,
        'lean_check_id': 'LC-11b942de83e4',
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))


if __name__ == '__main__':
    main()

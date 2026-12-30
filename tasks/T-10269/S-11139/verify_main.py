#!/usr/bin/env python3
"""Fresh independent checker for R1099.1 (written from scratch, stdlib only).

Checks, on integer models:
  (1) the division-free telescoping gate identity for many random t,q,p;
  (2) the support iff gate == 0  <->  q_t * B_t == 0;
  (3) the balanced-digit norm gap  x^2 + 2 <= (x + B*c)^2  for odd B >= 3;
  (4) the Stage 2 specialization B = 2^k + 1 (k >= 1).
Deterministic fixed seed; no network, no untrusted code.
"""
import itertools
import json
import random
import sys


def prod(xs):
    r = 1
    for x in xs:
        r *= x
    return r


def gate(t, q, p):
    total = 0
    for j in range(t):
        idx = [h for h in range(t + 1) if h != j and h != j + 1]
        total += (q[j + 1] * p[j] - q[j] * p[j + 1]) * prod(p[h] for h in idx)
    return total


def rhs(t, q, p):
    return q[t] * prod(p[h] for h in range(t + 1) if h != t)


def check_telescoping(rng, cases_per_t=4000):
    n = 0
    for t in range(0, 14):
        for _ in range(cases_per_t):
            q = [rng.randint(-6, 6) for _ in range(t + 1)]
            q[0] = 0  # hypothesis q 0 = 0
            p = [rng.randint(-6, 6) for _ in range(t + 1)]
            if gate(t, q, p) != rhs(t, q, p):
                return False, n
            n += 1
    return True, n


def check_support(rng, cases_per_t=1500):
    n = 0
    for t in range(0, 12):
        for _ in range(cases_per_t):
            q = [rng.randint(-4, 4) for _ in range(t + 1)]
            q[0] = 0  # hypothesis q 0 = 0
            p = [rng.randint(-4, 4) for _ in range(t + 1)]
            if (gate(t, q, p) == 0) != (rhs(t, q, p) == 0):
                return False, n
            n += 1
    return True, n


def balanced(B, x):
    return 2 * x + 1 <= B and -(B - 1) <= 2 * x


def check_norm_gap(limit=120, cmax=8):
    n = 0
    for B in range(3, limit + 1, 2):  # odd radix
        xs = range(-B, B + 1)
        for x in xs:
            if not balanced(B, x):
                continue
            for c in range(-cmax, cmax + 1):
                if c == 0:
                    continue
                if x * x + 2 > (x + B * c) ** 2:
                    return False, n
                n += 1
    return True, n


def check_two_pow(kmax=14, cmax=6):
    n = 0
    for k in range(1, kmax + 1):
        B = 2 ** k + 1
        if k <= 8:
            xs = range(-B, B + 1)
        else:
            xs = [random.Random(1000 + k).randint(-B, B) for _ in range(4000)]
        for x in xs:
            if not balanced(B, x):
                continue
            for c in range(-cmax, cmax + 1):
                if c == 0:
                    continue
                if x * x + 2 > (x + B * c) ** 2:
                    return False, n
                n += 1
    return True, n


def main():
    rng = random.Random(1099)
    ok1, n1 = check_telescoping(rng)
    ok2, n2 = check_support(rng)
    ok3, n3 = check_norm_gap()
    ok4, n4 = check_two_pow()
    ok = ok1 and ok2 and ok3 and ok4
    print(f"telescoping_cases={n1} support_cases={n2} "
          f"norm_gap_cases={n3} two_pow_cases={n4}")
    print('{"ok": true}' if ok else '{"ok": false}')
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""Independent deterministic checker for R1099.1 (stdlib only, from scratch).

Checks the algebraic identities formalized in Main.lean on explicit integer
models of the universal coordinate ring:
  (1) the division-free telescoping gate identity for random t, q, p;
  (2) the support equivalence gate == 0 <-> q_t * B_t == 0;
  (3) the balanced-digit norm gap x^2 + 2 <= (x + B*c)^2 for odd B >= 3;
  (4) the Stage 2 radix B = 2^k + 1 (k >= 1), with exhaustive balanced digits
      for k <= 8 and a non-degenerate deterministic balanced sample for k >= 9.
"""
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
    # q t times the product over h in {0,...,t-1} (all indices except t)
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
            q[0] = 0
            p = [rng.randint(-4, 4) for _ in range(t + 1)]
            if (gate(t, q, p) == 0) != (rhs(t, q, p) == 0):
                return False, n
            n += 1
    return True, n


def is_balanced(B, x):
    return 2 * x + 1 <= B and -(B - 1) <= 2 * x


def check_norm_gap(limit=120, cmax=8):
    n = 0
    for B in range(3, limit + 1, 2):  # odd radices
        h = (B - 1) // 2
        for x in range(-h, h + 1):
            assert is_balanced(B, x)
            for c in range(-cmax, cmax + 1):
                if c == 0:
                    continue
                if x * x + 2 > (x + B * c) ** 2:
                    return False, n
                n += 1
    return True, n


def check_two_pow(kmax=14, n_sample=4000, cmax=6):
    n = 0
    for k in range(1, kmax + 1):
        B = 2 ** k + 1
        h = (B - 1) // 2
        if k <= 8:
            xs = list(range(-h, h + 1))  # exhaustive balanced digits
        else:
            rng = random.Random(20261230 + k)
            xs = {-h, -(h - 1), -1, 0, 1, h - 1, h}
            for _ in range(n_sample):
                xs.add(rng.randint(-h, h))
            xs = sorted(xs)
        if len(xs) <= 1:
            return False, n
        for x in xs:
            assert is_balanced(B, x)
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
    ok = bool(ok1 and ok2 and ok3 and ok4)
    print(f"telescoping_cases={n1} support_cases={n2} "
          f"norm_gap_cases={n3} two_pow_cases={n4}")
    print('{"ok": true}' if ok else '{"ok": false}')
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

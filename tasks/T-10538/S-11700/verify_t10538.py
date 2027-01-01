#!/usr/bin/env python3
"""Deterministic finite verifier for T-10538 (OMDL generic-group bound).

Checks the four formalized statements on small prime fields by exact finite
enumeration:
  1. collision set cardinality of distinct affine forms over F_r^k;
  2. oracle-only winning cardinality |{x : g(h(x)) = x}| <= r^m;
  3. total winning-or-collision union bound
     2|W| <= (q(q-1) + 2) r^(k-1) for m <= k-1;
  4. the implication 2|W| >= r^k => q(q-1) >= r - 2.
Uses only the Python standard library.  Final stdout line is
ECDLP_RESULT_JSON: <json> with scalar-only top-level values.
"""
import itertools
import json
from math import prod

PRIMES = (2, 3, 5, 7)
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17)


def add_vec(u, v, r):
    return tuple((a + b) % r for a, b in zip(u, v))


def scale_vec(a, u, r):
    return tuple((a * b) % r for b in u)


def eval_form(form, x, r):
    c, a = form
    return (c + sum(ai * xi for ai, xi in zip(a, x))) % r


def enumerate_points(r, k):
    return list(itertools.product(range(r), repeat=k))


def main() -> int:
    violations = 0
    collision_cases = 0
    oracle_cases = 0
    union_cases = 0
    implication_cases = 0
    max_points_enumerated = 0

    # Exact finite-field checks for small r and k.
    for r in PRIMES:
        for k in (1, 2):
            points = enumerate_points(r, k)
            max_points_enumerated = max(max_points_enumerated, len(points))
            pow_r = r ** (k - 1)
            # Affine-form pairs: all forms with coefficients in {-1,0,1} and c in {0,1}.
            coeff_choices = list(itertools.product((-1, 0, 1), repeat=k))
            forms = []
            for c in (0, 1):
                for a in coeff_choices:
                    forms.append((c % r, tuple(ai % r for ai in a)))
            # Limit deterministic pair sweep for speed.
            for idx in range(min(len(forms), 18)):
                for jdx in range(idx + 1, min(len(forms), 18)):
                    L1, L2 = forms[idx], forms[jdx]
                    if L1 == L2:
                        continue
                    coll = [x for x in points if eval_form(L1, x, r) == eval_form(L2, x, r)]
                    collision_cases += 1
                    if len(coll) > pow_r:
                        violations += 1
                    # Also exercise a constant-difference pair (empty collision).
            # Explicit constant-difference pair.
            L1 = (0, (0,) * k)
            L2 = (1 % r, (0,) * k)
            if r > 1:
                coll = [x for x in points if eval_form(L1, x, r) == eval_form(L2, x, r)]
                collision_cases += 1
                if len(coll) > pow_r:
                    violations += 1

            # Oracle-only winning set and union bound with deterministic
            # hash-like functions h and g.
            for m in range(0, k):
                m_pow = r ** m
                h_table = {}
                for idx, x in enumerate(points):
                    # Deterministic h : F_r^k -> F_r^m.
                    vals = []
                    t = idx * 7 + 3
                    for _ in range(m):
                        vals.append((t // max(1, r)) % r)
                        t = t * 5 + 1
                    h_table[x] = tuple(vals)
                g_table = {}
                for y in range(m_pow):
                    yv = []
                    t = y
                    for _ in range(m):
                        yv.append(t % r)
                        t //= r
                    # g : F_r^m -> F_r^k from deterministic list.
                    gv = []
                    s = y * 11 + 5
                    for _ in range(k):
                        gv.append(s % r)
                        s = s * 3 + 1
                    g_table[tuple(yv)] = tuple(gv)
                oracle_wins = [x for x in points if g_table[h_table[x]] == x]
                oracle_cases += 1
                if len(oracle_wins) > m_pow:
                    violations += 1

                # Build q distinct affine forms and check W union bound.
                q = min(5, len(forms))
                Ls = forms[:q]
                W = set()
                for x in points:
                    in_W = g_table[h_table[x]] == x
                    if not in_W:
                        for u in range(q):
                            for v in range(u + 1, q):
                                if eval_form(Ls[u], x, r) == eval_form(Ls[v], x, r):
                                    in_W = True
                                    break
                            if in_W:
                                break
                    if in_W:
                        W.add(x)
                union_cases += 1
                if 2 * len(W) > (q * (q - 1) + 2) * pow_r:
                    violations += 1
                if 2 * len(W) >= r ** k and q * (q - 1) < r - 2:
                    violations += 1

    # Direct numerical check of the combined union-bound implication across
    # a broader grid of primes, bit lengths, oracle counts, and query counts.
    for r in SMALL_PRIMES:
        for k in (1, 2, 3, 4, 5):
            rk = r ** k
            rkm1 = r ** (k - 1)
            for m in range(0, k):
                rm = r ** m
                if rm > rkm1:
                    violations += 1
                for q in range(0, 21):
                    implication_cases += 1
                    # If the worst-case bound allows success >= 1/2, the query
                    # floor must hold.
                    if rk <= (q * (q - 1) + 2) * rkm1:
                        if q * (q - 1) < r - 2:
                            violations += 1

    result = {
        "ok": violations == 0,
        "task": "T-10538",
        "collision_cases": collision_cases,
        "oracle_cases": oracle_cases,
        "union_cases": union_cases,
        "implication_cases": implication_cases,
        "max_points_enumerated": max_points_enumerated,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

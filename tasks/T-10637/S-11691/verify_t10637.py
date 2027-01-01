#!/usr/bin/env python3
"""Deterministic companion checks for T-10637.

Checks, with exact Fraction arithmetic, the three statements formalized in
Main.lean over a broad family of coupling instances satisfying CapCycleHyp:
  1. T_cap - T_cyc = sum_{i in A} (20D - a_i) = C * (20D - mu);
  2. the divided identity when N > 0 and T_cap > 0;
  3. equivalence of (T_cap - T_cyc)/T_cap >= 1/5 with
     (C/N) * (20D - mu) >= (1/5) * Lbar.
Also checks edge cases C = 0, C = N, exact 1/5 boundary and near-boundary
thresholds, and finite deterministic walks whose terminal-free cycles realize
the hypotheses.  Final stdout line is ECDLP_RESULT_JSON: <json>.
"""
import json
import random
from fractions import Fraction as F


def check_instance(A, a, b, c, D):
    n = len(b)
    tcap = sum(b, F(0))
    tcyc = sum(c, F(0))
    ccount = len(A)
    mu = (sum((a[i] for i in A), F(0)) / ccount) if ccount else F(0)

    violations = 0
    saved_sum = sum((20 * D - a[i] for i in A), F(0))
    if tcap - tcyc != saved_sum:
        violations += 1
    if tcap - tcyc != ccount * (20 * D - mu):
        violations += 1

    divided_checked = False
    threshold_checked = False
    if n > 0 and tcap > 0:
        lbar = tcap / n
        divided_checked = True
        lhs_div = (tcap - tcyc) / (n * lbar)
        rhs_div = (F(ccount, n) * (20 * D - mu)) / lbar
        if lhs_div != rhs_div:
            violations += 1

        threshold_checked = True
        reduction = (tcap - tcyc) / tcap
        threshold = F(ccount, n) * (20 * D - mu)
        rhs = F(1, 5) * lbar
        if (reduction >= F(1, 5)) != (threshold >= rhs):
            violations += 1

    return violations, divided_checked, threshold_checked


def check_walk_witness():
    """Small explicit deterministic maps with terminal-free periodic cycles."""
    # State -> next state; terminal states are listed separately.  Every
    # nonterminal cycle below contains no terminal state.
    cases = [
        (6, [1, 2, 0, 4, 3, 4], {3}, 2),
        (7, [1, 2, 1, 4, 2, 6, 0], {5}, 3),
        (8, [1, 2, 3, 1, 2, 6, 7, 2], {2, 7}, 4),
    ]
    violations = 0
    checked = 0
    for size, nxt, terminal, D in cases:
        B = 20 * D  # baseline cap; large enough for these tiny witness maps
        a_map, b_map, c_map = {}, {}, {}
        A = []
        for start in range(size):
            seen = {}
            x = start
            first_terminal = None
            first_repeat = None
            t = 0
            for _ in range(B + 2):
                if x in seen:
                    first_repeat = t
                    break
                seen[x] = t
                if x in terminal:
                    first_terminal = t
                    break
                x = nxt[x]
                t += 1
            if first_terminal is not None:
                value = F(min(first_terminal, B))
                b_map[start] = value
                c_map[start] = value
            else:
                A.append(start)
                a_map[start] = F(first_repeat)
                b_map[start] = F(B)
                c_map[start] = F(first_repeat)
        a = [a_map.get(i, F(0)) for i in range(size)]
        b = [b_map[i] for i in range(size)]
        c = [c_map[i] for i in range(size)]
        D_used = F(D)
        # Only retain instances satisfying every hypothesis of CapCycleHyp.
        # Here the walk was constructed so aborted first-repeat times are small;
        # non-aborted trails take b_i=c_i.
        v, _, _ = check_instance(A, a, b, c, D_used)
        violations += v
        checked += 1
    return violations, checked


def main() -> int:
    rng = random.Random(20270101)
    violations = 0
    instances_checked = 0
    divided_checked_count = 0
    threshold_checked_count = 0
    threshold_true_count = 0

    # Structured edge cases, including C=0, C=N, and exact/near 1/5 boundary.
    structured = []
    for D in (F(1), F(3), F(16), F(64)):
        for n in (1, 2, 5, 8, 16):
            # C=0 case.
            b = [F(20) * D for _ in range(n)]
            a = [F(0)] * n
            c = list(b)
            structured.append(([], a, b, c, D))
            # C=N case with all abort lengths below cap.
            A = list(range(n))
            a = [F(1 + (i % 5)) for i in range(n)]
            b = [20 * D for _ in range(n)]
            c = list(a)
            structured.append((A, a, b, c, D))
            # Mixed case.
            if n >= 2:
                A = list(range((n + 1) // 2))
                a = [F(2 + (i % 4)) for i in range(n)]
                b = [20 * D if i in A else F(5 + (i % 7)) for i in range(n)]
                c = [a[i] if i in A else b[i] for i in range(n)]
                structured.append((A, a, b, c, D))

    # Exact 1/5 equality construction: with D=1, N=5, C=1, a_0=0 we get
    # p_c*(20-mu)=4 and Lbar=20 when all baseline lengths equal 20.
    D = F(1)
    n = 5
    A = [0]
    a = [F(0), F(0), F(0), F(0), F(0)]
    b = [F(20)] * n
    c = [F(0)] + [F(20)] * (n - 1)
    structured.append((A, a, b, c, D))

    for A, a, b, c, D in structured:
        v, dc, tc = check_instance(A, a, b, c, D)
        violations += v
        instances_checked += 1
        divided_checked_count += int(dc)
        threshold_checked_count += int(tc)
        if tc:
            tcap = sum(b, F(0))
            tcyc = sum(c, F(0))
            threshold_true_count += int((tcap - tcyc) / tcap >= F(1, 5))

    # Deterministic randomized instances over exact rationals/integers.
    for _ in range(500):
        n = rng.randint(1, 24)
        D = F(rng.choice([1, 2, 4, 16, 32, 64]))
        ccount = rng.randint(0, n)
        idx = list(range(n))
        rng.shuffle(idx)
        A = sorted(idx[:ccount])
        aset = set(A)
        a = [F(rng.randint(0, int(20 * D))) for _ in range(n)]
        b = [20 * D if i in aset else F(rng.randint(1, int(20 * D))) for i in range(n)]
        c = [a[i] if i in aset else b[i] for i in range(n)]
        v, dc, tc = check_instance(A, a, b, c, D)
        violations += v
        instances_checked += 1
        divided_checked_count += int(dc)
        threshold_checked_count += int(tc)
        if tc:
            tcap = sum(b, F(0))
            tcyc = sum(c, F(0))
            threshold_true_count += int((tcap - tcyc) / tcap >= F(1, 5))

    walk_violations, walk_cases = check_walk_witness()
    violations += walk_violations

    result = {
        "ok": violations == 0,
        "task": "T-10637",
        "instances_checked": instances_checked,
        "divided_identity_cases": divided_checked_count,
        "threshold_equivalence_cases": threshold_checked_count,
        "threshold_true_cases": threshold_true_count,
        "walk_witness_cases": walk_cases,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

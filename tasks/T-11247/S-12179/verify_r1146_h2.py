#!/usr/bin/env python3
"""Independent arithmetic verifier for ECDLP.R1146.H2.

Checks the exact natural-number statement over deterministic edge cases and a
pseudo-random grid.  Nat subtraction is modelled as max(r - 1, 0).  Prints a
compact JSON object on the final stdout line.
"""
import json
import random


def sub1(n):
    return n - 1 if n > 0 else 0


def check(r, d, dmax, c, w1, waux, wtot):
    if not (d <= dmax):
        return None
    if not (sub1(r) <= c * d * w1 * w1):
        return None
    if not (w1 + waux <= wtot):
        return None
    lhs = sub1(r)
    a = c * dmax * w1 * w1
    b = c * dmax * wtot * wtot
    if not (lhs <= a and lhs <= b):
        return False
    return True


def main():
    cases = []
    # Exhaustive tiny edge grid, including zero divisors and zero work terms.
    for r in range(0, 9):
        for d in range(0, 6):
            for dmax in range(0, 6):
                for c in range(0, 5):
                    for w1 in range(0, 6):
                        for waux in range(0, 5):
                            for wtot in range(0, 8):
                                cases.append((r, d, dmax, c, w1, waux, wtot))
    # Random larger cases, biased to make the hypotheses satisfiable.
    rng = random.Random(1146)
    for _ in range(20000):
        d = rng.randint(0, 20)
        dmax = rng.randint(d, 30)
        c = rng.randint(0, 10)
        w1 = rng.randint(0, 12)
        waux = rng.randint(0, 12)
        wtot = rng.randint(w1, w1 + waux + 5)
        r = rng.choice([0, 1, 2, 3, 4, 5, 7, 11])
        # Pick r so that r - 1 is within a plausible work bound.
        if rng.random() < 0.5:
            r = min(r, d * c * w1 * w1 + 2)
        cases.append((r, d, dmax, c, w1, waux, wtot))

    violations = []
    checked = 0
    for t in cases:
        ok = check(*t)
        if ok is False:
            violations.append(t)
        elif ok is True:
            checked += 1
    result = {
        "ok": len(violations) == 0,
        "cases": len(cases),
        "satisfied": checked,
        "violations": len(violations),
        "first_violation": violations[0] if violations else None,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()
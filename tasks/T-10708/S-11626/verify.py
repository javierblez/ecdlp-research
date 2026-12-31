#!/usr/bin/env python3
"""Fresh pure-stdlib verifier for the R1117.H2 balance chain.

Checks the arithmetic identities and inequalities used by Main.lean over an
exhaustive grid of small natural numbers, then prints a compact JSON result.
No code from any other submission is imported or executed.
"""

import json


def amgm_sq(a, b):
    return 4 * a * b <= (a + b) ** 2


def check_point(w_rel, w_la, w_ic, f, g, r):
    if not (1 <= g):
        return True
    h_rel = g * r <= w_rel * (f ** 2)
    h_la = f ** 2 <= w_la
    h_tot = w_rel + w_la <= w_ic
    if not (h_rel and h_la and h_tot):
        return True
    c1 = 4 * w_rel * w_la <= w_ic ** 2
    c2 = 4 * g * r <= 4 * w_rel * w_la
    c3 = 4 * r <= 4 * g * r
    c4 = 4 * g * r <= w_ic ** 2
    c5 = 4 * r <= w_ic ** 2
    return c1 and c2 and c3 and c4 and c5


def main():
    amgm_ok = all(
        amgm_sq(a, b) for a in range(0, 65) for b in range(0, 65)
    )
    # Exhaustive small-grid check including boundary cases and tight balances.
    checked = 0
    for g in range(1, 7):
        for r in range(1, 13):
            for f in range(1, 9):
                for w_rel in range(0, 33):
                    for w_la in range(f * f, f * f + 17):
                        # Test both minimal total work and an inflated total work.
                        for w_ic in (w_rel + w_la, w_rel + w_la + 5):
                            if not check_point(w_rel, w_la, w_ic, f, g, r):
                                print(json.dumps({"ok": False, "counterexample": [
                                    w_rel, w_la, w_ic, f, g, r]}))
                                return
                            checked += 1
    # Explicit witness of the tight balanced equality (W_rel = F^2, g=1).
    example = {
        "W_rel": 9, "W_LA": 9, "W_IC": 18, "F": 3, "g": 1, "r": 81,
        "chain": [4 * 1 * 81, 4 * 9 * 9, 18 ** 2],
        "all_hold": 4 * 1 * 81 <= 4 * 9 * 9 <= 18 ** 2,
    }
    ok = amgm_ok and example["all_hold"] and checked > 0
    print(json.dumps({
        "ok": ok,
        "amgm_checked_pairs": 65 * 65,
        "chain_instances_checked": checked,
        "tight_witness": example,
    }))


if __name__ == "__main__":
    main()

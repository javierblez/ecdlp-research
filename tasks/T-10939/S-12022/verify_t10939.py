#!/usr/bin/env python3
"""Deterministic verifier for T-10939 (R1125 cubic AM-GM equality/witness)."""
import json


def h1_holds(F, T, r, Wrel, WLA, Wtot):
    return (1 <= F and r <= T * F * F and F * T <= Wrel
            and F * F <= WLA and Wrel + WLA <= Wtot)


def main():
    eq_cases = eq_ok = 0
    for b in range(1, 21):
        for a in range(0, 81):
            eq_cases += 1
            lhs = (27 * a * a * b == 4 * (a + b) ** 3)
            rhs = (a == 2 * b)
            if lhs == rhs:
                eq_ok += 1
    # Check H1 equality iff over small tuples.
    h1_cases = h1_ok = 0
    for F in range(1, 5):
        for T in range(0, 9):
            for r in range(0, T * F * F + 1):
                for Wrel in range(F * T, F * T + 3):
                    for WLA in range(F * F, F * F + 3):
                        for Wtot in range(Wrel + WLA, Wrel + WLA + 3):
                            if not h1_holds(F, T, r, Wrel, WLA, Wtot):
                                continue
                            h1_cases += 1
                            eq = (27 * r * r == 4 * Wtot ** 3)
                            cond = (T == 2 * F and r == T * F * F
                                    and Wtot == F * T + F * F)
                            if eq == cond:
                                h1_ok += 1
    witness_ok = (27 * 16 ** 2 == 4 * 12 ** 3 == 6912
                  and 4 == 2 * 2 and 16 == 4 * 2 ** 2
                  and 12 == 2 * 4 + 2 ** 2)
    summary = {
        "ok": eq_cases == eq_ok and h1_cases == h1_ok and witness_ok,
        "amgm_eq_cases": eq_cases, "amgm_eq_passed": eq_ok,
        "h1_eq_cases": h1_cases, "h1_eq_passed": h1_ok,
        "witness_ok": witness_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

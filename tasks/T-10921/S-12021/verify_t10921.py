#!/usr/bin/env python3
"""Deterministic verifier for T-10921 (three-factor PH conservation)."""
import json
import random


def check(A, B, C, Wa, Wb, Wc, Wph):
    if not (A <= Wa * Wa and B <= Wb * Wb and C <= Wc * Wc
            and Wa + Wb + Wc <= Wph):
        return True
    return (A + B + C <= Wph * Wph
            and 27 * A * B * C <= Wph ** 6)


def main():
    cases = ok = 0
    for Wa in range(0, 7):
        for Wb in range(0, 7):
            for Wc in range(0, 7):
                for e in range(0, 4):
                    Wph = Wa + Wb + Wc + e
                    for A in range(0, Wa * Wa + 1, max(1, Wa * Wa // 2 + 1)):
                        for B in range(0, Wb * Wb + 1, max(1, Wb * Wb // 2 + 1)):
                            for C in range(0, Wc * Wc + 1, max(1, Wc * Wc // 2 + 1)):
                                cases += 1
                                if check(A, B, C, Wa, Wb, Wc, Wph):
                                    ok += 1
    rng = random.Random(112421)
    big = bigok = 0
    for _ in range(5000):
        Wa = rng.randint(0, 1000)
        Wb = rng.randint(0, 1000)
        Wc = rng.randint(0, 1000)
        Wph = Wa + Wb + Wc + rng.randint(0, 1000)
        A = rng.randint(0, Wa * Wa)
        B = rng.randint(0, Wb * Wb)
        C = rng.randint(0, Wc * Wc)
        big += 1
        if check(A, B, C, Wa, Wb, Wc, Wph):
            bigok += 1
    summary = {"ok": cases == ok and big == bigok,
               "grid_cases_checked": cases, "grid_cases_passed": ok,
               "large_samples_checked": big, "large_samples_passed": bigok}
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

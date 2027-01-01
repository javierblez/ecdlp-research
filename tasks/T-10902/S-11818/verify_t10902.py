#!/usr/bin/env python3
"""Deterministic arithmetic verifier for ECDLP.R1123.H1.

Checks the three conservation laws of the van Oorschot-Wiener PCS theorem:

  (1) r + (M * D)^2 <= W_par^2
  (2) r <= W_par^2
  (3) r <= M^2 * T_el^2

for every natural tuple satisfying
  M >= 1, T_hit + D <= T_el, M * T_el <= W_par, r <= (M * T_hit)^2.

Only pure Python stdlib is used.  The script prints a compact JSON object on
the final stdout line.
"""

import json


def check_case(r, M, Thit, Tel, D, Wpar):
    """Return True iff all hypotheses and all conclusions hold."""
    if not (M >= 1 and Thit + D <= Tel and M * Tel <= Wpar
            and r <= (M * Thit) ** 2):
        return True
    c1 = r + (M * D) ** 2 <= Wpar ** 2
    c2 = r <= Wpar ** 2
    c3 = r <= (M ** 2) * (Tel ** 2)
    return c1 and c2 and c3


def main():
    failures = 0
    exhaustive_cases = 0
    strict_dp = 0
    tight_total = 0

    # Exhaustive small-range audit, including all r up to the birthday floor.
    for M in range(1, 5):
        for Thit in range(0, 9):
            birthday_floor = (M * Thit) ** 2
            for D in range(0, 6):
                for extra_t in range(0, 3):
                    Tel = Thit + D + extra_t
                    for extra_w in range(0, 4):
                        Wpar = M * Tel + extra_w
                        for r in range(0, birthday_floor + 1):
                            exhaustive_cases += 1
                            if not check_case(r, M, Thit, Tel, D, Wpar):
                                failures += 1
                            if r + (M * D) ** 2 <= Wpar ** 2:
                                if M * D > 0 and r + (M * D) ** 2 < Wpar ** 2:
                                    strict_dp += 1
                                if (r == birthday_floor and D == 0
                                        and extra_t == 0 and extra_w == 0):
                                    tight_total += 1

    # Deterministic LCG sample over larger parameter ranges (no randomness
    # from the system, fully reproducible across Python versions).
    state = 0x1123_0000_0000_0001
    mask = (1 << 61) - 1

    def nxt(bound):
        nonlocal state
        state = (state * 6364136223846793005 + 1442695040888963407) & mask
        return state % bound

    deterministic_cases = 0
    for _ in range(20000):
        M = 1 + nxt(10 ** 6)
        Thit = nxt(10 ** 12)
        D = nxt(10 ** 6)
        extra_t = nxt(10 ** 6)
        Tel = Thit + D + extra_t
        extra_w = nxt(10 ** 6)
        Wpar = M * Tel + extra_w
        birthday = (M * Thit) ** 2
        r = nxt(birthday + 1) if birthday < (1 << 61) else nxt(1 << 61)
        if r > birthday:
            r = birthday
        deterministic_cases += 1
        if not check_case(r, M, Thit, Tel, D, Wpar):
            failures += 1

    result = {
        "ok": failures == 0,
        "theorem": "ECDLP.R1123.H1",
        "exhaustive_cases": exhaustive_cases,
        "deterministic_cases": deterministic_cases,
        "failures": failures,
        "strict_dp_witnesses": strict_dp,
        "tight_total_witnesses": tight_total,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

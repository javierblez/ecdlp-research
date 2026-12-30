#!/usr/bin/env python3
"""Reproducer for ECDLP.R1101.H1 (Cheon Auxiliary-Input r^(1/4) AM-GM bound).

Independently checks that for every tested (r, d, T1, T2) in N satisfying
    d >= 1,  T1^2 >= d,  d * T2^2 >= r,
the exact lower bound (T1 + T2)^4 >= 16 * r holds.

This is the machine-checkable companion to reductions/R1101.lean.
Pure standard library only; runs in well under 120s.
"""
import random


def check(r, d, T1, T2):
    assert d >= 1, (r, d, T1, T2)
    assert T1 * T1 >= d, (r, d, T1, T2)
    assert d * T2 * T2 >= r, (r, d, T1, T2)
    assert (T1 + T2) ** 4 >= 16 * r, (r, d, T1, T2)


def main() -> None:
    random.seed(20261230)
    count = 0

    # Exhaustive small grid over all parameter combinations satisfying the premises.
    for r in range(1, 41):
        for d in range(1, 41):
            for T1 in range(0, 26):
                if T1 * T1 < d:
                    continue
                for T2 in range(0, 26):
                    if d * T2 * T2 < r:
                        continue
                    check(r, d, T1, T2)
                    count += 1

    # Random larger cases to gain confidence beyond the exhaustive grid.
    for _ in range(20000):
        r = random.randint(1, 5000)
        d = random.randint(1, 200)
        T1 = d  # d >= 1 => T1^2 = d^2 >= d
        T2 = 0
        while d * T2 * T2 < r and T2 < 1000:
            T2 += 1
        if T2 >= 1000:
            continue
        check(r, d, T1, T2)
        count += 1

    # Compact JSON result on the final stdout line.
    print("ECDLP_RESULT_JSON: {\"ok\": true, \"checked\": %d}" % count)


if __name__ == "__main__":
    main()

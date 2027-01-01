#!/usr/bin/env python3
"""Deterministic pure-stdlib verification of ECDLP.R1119.H1 inequalities.

Checks the exact cubic factor identity and all four clauses on an exhaustive
extreme-case grid plus deterministic interior samples. No submission code is
executed; this script is self-contained.
"""
import json


def check_case(S, T, r, B_adv, W_tot):
    # (a) exact cubic AM-GM and its factor identity
    lhs = 4 * (S + T) ** 3
    rhs = 27 * S * T ** 2
    assert lhs >= rhs, (S, T, lhs, rhs)
    assert lhs - rhs == (T - 2 * S) ** 2 * (4 * T + S)
    # (b) S >= 1 total-work conservation
    if S >= 1:
        assert 8 * W_tot ** 3 >= 27 * r, (S, T, r, W_tot)
        assert W_tot ** 3 >= 3 * r, (S, T, r, W_tot)
    # (c) advice upper bound
    if S <= B_adv:
        assert (B_adv + 1) * T ** 2 >= r, (S, T, B_adv, r)
    # (d) uniform collapse
    if S == 0:
        assert T ** 2 >= r, (T, r)


def main():
    cases = 0
    # Extremal grid: r and W_tot chosen at their tightest legal values;
    # monotonicity implies all smaller r and larger W_tot also hold.
    for S in range(0, 201):
        for T in range(0, 201):
            r = (S + 1) * T ** 2
            W_tot = S + T
            for B_adv in (S, S + 7, S + 101):
                check_case(S, T, r, B_adv, W_tot)
                cases += 1
    # Deterministic interior samples with slack in r and W_tot.
    seed = 123456789
    for _ in range(20000):
        seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
        S = seed % 500
        seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
        T = seed % 300
        rmax = (S + 1) * T ** 2
        seed = (1103515245 * seed + 12345) & 0x7FFFFFFF
        r = seed % (rmax + 1)
        W_tot = S + T + (seed % 17)
        B_adv = S + (seed % 23)
        check_case(S, T, r, B_adv, W_tot)
        cases += 1
    print("verified %d inequality instances" % cases)
    print(json.dumps({"ok": True, "cases": cases, "checks": ["cubic_amgm", "work_27r", "work_3r", "advice_cap", "uniform_collapse"]}))


if __name__ == "__main__":
    main()

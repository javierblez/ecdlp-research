#!/usr/bin/env python3
"""Deterministic verifier for T-11101 (ECDLP.R1134.H2).

Checks integer implications
  (s*b_leak>=B_r, d>=s+1, C_samp>=1, C_SVP>=1,
   W_BKZ>=d*C_SVP, W_HNP>=s*C_samp+W_BKZ)
  => b_leak*d>=B_r+b_leak and
     b_leak*W_HNP >= B_r*(C_samp+C_SVP)+b_leak*C_SVP
over grid, large samples, and edge cases.
"""
import json
import random


def check(Br, b, s, d, Cs, Cv, Wbkz, Whnp):
    if not (s * b >= Br and d >= s + 1 and Cs >= 1 and Cv >= 1
            and Wbkz >= d * Cv and Whnp >= s * Cs + Wbkz):
        return True
    return (b * d >= Br + b
            and b * Whnp >= Br * (Cs + Cv) + b * Cv)


def main():
    cases = ok = 0
    for Br in range(0, 20):
        for b in range(1, 6):
            for s in range(0, 7):
                if s * b < Br:
                    continue
                for d in range(s + 1, s + 5):
                    for Cs in (1, 2, 5):
                        for Cv in (1, 3):
                            for extra1 in (0, 1, 4):
                                Wbkz = d * Cv + extra1
                                for extra2 in (0, 2):
                                    Whnp = s * Cs + Wbkz + extra2
                                    cases += 1
                                    if check(Br, b, s, d, Cs, Cv,
                                             Wbkz, Whnp):
                                        ok += 1
    rng = random.Random(113402)
    big = bigok = 0
    for _ in range(5000):
        b = rng.randint(1, 1000)
        s = rng.randint(1, 10**4)
        Br = rng.randint(0, s * b)
        d = s + 1 + rng.randint(0, 10**4)
        Cs = rng.randint(1, 10**4)
        Cv = rng.randint(1, 10**4)
        Wbkz = d * Cv + rng.randint(0, 10**8)
        Whnp = s * Cs + Wbkz + rng.randint(0, 10**8)
        big += 1
        if check(Br, b, s, d, Cs, Cv, Wbkz, Whnp):
            bigok += 1
    edges = [
        (0, 1, 0, 1, 1, 1, 1, 1),
        (7, 2, 4, 5, 1, 1, 5, 9),
        (101, 3, 34, 35, 2, 3, 105, 173),
        (1000003, 17, 58824, 58825, 5, 7, 411775, 705895),
    ]
    edge_ok = all(check(*row) for row in edges)
    summary = {
        "ok": cases == ok and big == bigok and edge_ok,
        "grid_cases_checked": cases,
        "grid_cases_passed": ok,
        "large_samples_checked": big,
        "large_samples_passed": bigok,
        "edge_cases_ok": edge_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

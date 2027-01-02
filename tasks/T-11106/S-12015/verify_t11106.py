#!/usr/bin/env python3
"""Deterministic verifier for T-11106 (ECDLP.R1135.H1)."""
import json
import random


def check(en, ed, K, Cb, Ca, Wcall, Wwc):
    if not (1 <= en <= ed and K * en >= ed and Cb >= 1 and Ca >= 1
            and Wcall >= Cb + Ca and Wwc >= K * Wcall):
        return True
    return (en * Wwc >= ed * (Cb + Ca)
            and en * en * Wwc * Wwc >= ed * ed * Ca * Ca)


def main():
    cases = ok = 0
    for ed in range(1, 10):
        for en in range(1, ed + 1):
            for K in range(1, 12):
                if K * en < ed:
                    continue
                for Cb in range(1, 5):
                    for Ca in range(1, 5):
                        for e1 in (0, 1, 4):
                            Wcall = Cb + Ca + e1
                            for e2 in (0, 2, 5):
                                Wwc = K * Wcall + e2
                                cases += 1
                                if check(en, ed, K, Cb, Ca, Wcall, Wwc):
                                    ok += 1
    rng = random.Random(113501)
    big = bigok = 0
    for _ in range(5000):
        ed = rng.randint(1, 10**5)
        en = rng.randint(1, ed)
        K = (ed + en - 1) // en + rng.randint(0, 100)
        Cb = rng.randint(1, 10**4)
        Ca = rng.randint(1, 10**4)
        Wcall = Cb + Ca + rng.randint(0, 10**5)
        Wwc = K * Wcall + rng.randint(0, 10**6)
        big += 1
        if check(en, ed, K, Cb, Ca, Wcall, Wwc):
            bigok += 1
    edges = [(1, 1, 1, 1, 1, 2, 2), (3, 4, 2, 1, 1, 2, 4),
             (7, 10, 2, 5, 7, 12, 24)]
    edge_ok = all(check(*row) for row in edges)
    summary = {
        "ok": cases == ok and big == bigok and edge_ok,
        "grid_cases_checked": cases, "grid_cases_passed": ok,
        "large_samples_checked": big, "large_samples_passed": bigok,
        "edge_cases_ok": edge_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Deterministic verifier for T-11107 (ECDLP.R1135.H2)."""
import json
import random


def check(r, K, Cb, Ca, Cv, Wwc):
    if not (Wwc <= K * (Cb + Ca + Cv) and Wwc * Wwc >= r
            and Ca >= Cb + Cv):
        return True
    return (K * K * (Cb + Ca + Cv) ** 2 >= r
            and 4 * K * K * Ca * Ca >= r)


def main():
    cases = ok = 0
    for r in range(0, 30):
        for K in range(1, 6):
            for Cb in range(0, 4):
                for Cv in range(0, 4):
                    for Ca in range(Cb + Cv, Cb + Cv + 5):
                        S = Cb + Ca + Cv
                        # Wwc integer satisfying ceil(sqrt(r)) <= Wwc <= K*S
                        w = 0
                        while w * w < r:
                            w += 1
                        for Wwc in range(w, K * S + 1, max(1, K * S // 4 + 1)):
                            cases += 1
                            if check(r, K, Cb, Ca, Cv, Wwc):
                                ok += 1
                        if w <= K * S:
                            cases += 1
                            if check(r, K, Cb, Ca, Cv, K * S):
                                ok += 1
    rng = random.Random(113502)
    big = bigok = 0
    for _ in range(5000):
        r = rng.randint(0, 10**9)
        K = rng.randint(1, 10**4)
        Cb = rng.randint(0, 10**4)
        Cv = rng.randint(0, 10**4)
        Ca = Cb + Cv + rng.randint(0, 10**4)
        S = Cb + Ca + Cv
        w = int(r ** 0.5) + 1
        while w * w < r:
            w += 1
        Wwc = min(K * S, w + rng.randint(0, max(1, K * S - w + 1)))
        big += 1
        if check(r, K, Cb, Ca, Cv, Wwc):
            bigok += 1
    edges = [(0, 1, 0, 0, 0, 0), (7, 1, 0, 0, 0, 3),
             (101, 2, 1, 3, 2, 12), (1000003, 5, 3, 10, 7, 100)]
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

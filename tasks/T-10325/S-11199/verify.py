#!/usr/bin/env python3
"""Independent verifier for ECDLP.R1100.H2: 27 M^2 r <= 4 (P + M T)^3
given S <= P and r <= S T^2 (all naturals).

Checks the inequality exhaustively over a small grid and on random samples
satisfying the assumptions, then prints a compact JSON object on the last line.
"""
import random


def holds(P, S, T, M, r):
    return S <= P and r <= S * T * T and (27 * M * M * r <= 4 * (P + M * T) ** 3)


def main():
    random.seed(12345)
    checks = 0
    # Exhaustive small grid
    for P in range(0, 12):
        for S in range(0, P + 1):
            for T in range(0, 8):
                maxr = S * T * T
                for r in range(0, maxr + 1):
                    for M in range(0, 8):
                        assert holds(P, S, T, M, r), (P, S, T, M, r)
                        checks += 1
    # Random samples
    for _ in range(20000):
        P = random.randint(0, 200)
        S = random.randint(0, P)
        T = random.randint(0, 60)
        r = random.randint(0, S * T * T)
        M = random.randint(0, 200)
        assert holds(P, S, T, M, r), (P, S, T, M, r)
        checks += 1
    print("ECDLP_RESULT_JSON: {\"ok\": true, \"checks\": %d}" % checks)


if __name__ == "__main__":
    main()

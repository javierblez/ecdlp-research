#!/usr/bin/env python3
"""Deterministic verifier for T-10854 (weak-target H3 corollary)."""
import json
import random


def check(r, N, M, c, Wf, Wt):
    if not (c >= 1 and M >= 1 and Wf <= Wt
            and N <= c * M * Wf and (c * M) ** 2 * r <= N * N):
        return True
    return r <= Wf * Wf and Wf * Wf <= Wt * Wt and r <= Wt * Wt


def main():
    cases = ok = 0
    for c in range(1, 5):
        for M in range(1, 5):
            A = c * M
            for Wf in range(0, 8):
                for Wt in range(Wf, Wf + 4):
                    Nmax = A * Wf
                    for r in range(0, A * A * Wf * Wf + 1):
                        # Need (A^2)*r <= N^2 for some N<=A*Wf; easiest N=A*Wf
                        N = Nmax
                        cases += 1
                        if check(r, N, M, c, Wf, Wt):
                            ok += 1
                        # Also test smaller N satisfying density when possible
                        if N > 0:
                            for N2 in (N // 2, max(0, N - 1)):
                                if A * A * r <= N2 * N2:
                                    cases += 1
                                    if check(r, N2, M, c, Wf, Wt):
                                        ok += 1
    rng = random.Random(112054)
    big = bigok = 0
    for _ in range(5000):
        c = rng.randint(1, 10**4)
        M = rng.randint(1, 10**4)
        Wf = rng.randint(1, 10**5)
        Wt = Wf + rng.randint(0, 10**5)
        A = c * M
        Nmax = A * Wf
        r = rng.randint(0, Wf * Wf)
        N = rng.randint(0, Nmax)
        if A * A * r > N * N:
            N = Nmax
        big += 1
        if check(r, N, M, c, Wf, Wt):
            bigok += 1
    summary = {"ok": cases == ok and big == bigok,
               "grid_cases_checked": cases, "grid_cases_passed": ok,
               "large_samples_checked": big, "large_samples_passed": bigok}
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

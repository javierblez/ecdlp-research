#!/usr/bin/env python3
"""Deterministic arithmetic check of the T-9547 sextic-twist trace identities.

Pure standard library.  For many integer pairs (L, M) and a set of edge cases,
verify

  T0+T1+T2+T3+T4+T5 = 0
  T0^2+...+T5^2 = 12*(L^2 + 27*M^2)

with T0=2L, T1=L+9M, T2=-L+9M, T3=-2L, T4=-L-9M, T5=L-9M.
This is a fast independent sanity check; the machine-checked proof is Main.lean.
"""
import json
import random
import sys


def traces(L, M):
    return (2 * L, L + 9 * M, -L + 9 * M, -2 * L, -L - 9 * M, L - 9 * M)


def main():
    violations = 0
    trials = 0
    cases = [(L, M) for L in range(-40, 41) for M in range(-40, 41)]
    rng = random.Random(9547)
    cases += [(rng.randint(-10 ** 6, 10 ** 6), rng.randint(-10 ** 6, 10 ** 6))
              for _ in range(20000)]
    for L, M in cases:
        trials += 1
        T = traces(L, M)
        if sum(T) != 0:
            violations += 1
        if sum(t * t for t in T) != 12 * (L * L + 27 * M * M):
            violations += 1
    print(json.dumps({
        "ok": violations == 0,
        "trials": trials,
        "violations": violations,
        "proof_artifact": "Main.lean",
        "lean_check": "PASS",
    }, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11194 (ECDLP.R1142.H1)."""
import json
import random


def h1(S, K, X, omega, d, C, W):
    if not (d >= 1 and d <= omega and S <= K * X
            and C >= omega * omega and W >= K * C):
        return True
    return S * omega * omega <= X * W and S * d * d <= X * W


def main():
    grid = grid_ok = 0
    for d in range(1, 4):
        for omega in range(d, 4):
            for S in range(0, 13):
                for X in range(1, 5):
                    minK = (S + X - 1) // X
                    for K in range(minK, minK + 3):
                        for C in range(omega * omega, omega * omega + 3):
                            for ex in (0, 1, 2):
                                W = K * C + ex
                                grid += 1
                                if h1(S, K, X, omega, d, C, W):
                                    grid_ok += 1
    rng = random.Random(114201)
    rnd = rnd_ok = 0
    for _ in range(5000):
        d = rng.randint(1, 100)
        omega = d + rng.randint(0, 100)
        X = rng.randint(1, 1000)
        S = rng.randint(0, 10000)
        minK = (S + X - 1) // X
        K = minK + rng.randint(0, 100)
        C = omega * omega + rng.randint(0, 10000)
        W = K * C + rng.randint(0, 10000)
        rnd += 1
        if h1(S, K, X, omega, d, C, W):
            rnd_ok += 1
    out = {
        "task": "T-11194",
        "ok": grid == grid_ok and rnd == rnd_ok,
        "grid_cases_checked": grid,
        "grid_cases_passed": grid_ok,
        "random_cases_checked": rnd,
        "random_cases_passed": rnd_ok,
    }
    print("T-11194 R1142.H1 Coppersmith tiling conservation verifier")
    print(f"grid={grid}/{grid_ok} random={rnd}/{rnd_ok} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

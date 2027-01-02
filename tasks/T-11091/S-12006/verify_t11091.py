#!/usr/bin/env python3
"""Deterministic verifier for T-11091 (ECDLP.R1133.H1).

Pure-stdlib check of the integer implications
  (B1*B2>=r, W1>=B1, W2>=B2, W2D>=W1+W2, m>=1, m*R_eff>=r, W_eq^2>=R_eff)
  => W1*W2>=r, W2D^2>=4r, m*W_eq^2>=r
over a small grid, large deterministic samples, and edge cases.
"""
import json
import random


def check(r, m, B1, B2, W1, W2, W2D, Reff, Weq):
    if not (B1 * B2 >= r and W1 >= B1 and W2 >= B2 and W2D >= W1 + W2
            and m >= 1 and m * Reff >= r and Weq * Weq >= Reff):
        return True
    return (W1 * W2 >= r and W2D * W2D >= 4 * r
            and m * Weq * Weq >= r)


def main():
    cases = ok = 0
    for r in range(0, 30):
        for B1 in range(0, 6):
            for B2 in range(0, 6):
                if B1 * B2 < r:
                    continue
                for e1 in (0, 1, 3):
                    W1 = B1 + e1
                    for e2 in (0, 1, 3):
                        W2 = B2 + e2
                        for e3 in (0, 1, 4):
                            W2D = W1 + W2 + e3
                            for m in range(1, 5):
                                for Reff in range(0, 6):
                                    if m * Reff < r:
                                        continue
                                    for eW in (0, 1, 3):
                                        Weq = int(Reff ** 0.5)
                                        while Weq * Weq < Reff:
                                            Weq += 1
                                        Weq += eW
                                        cases += 1
                                        if check(r, m, B1, B2, W1, W2,
                                                 W2D, Reff, Weq):
                                            ok += 1
    rng = random.Random(113301)
    big = bigok = 0
    for _ in range(5000):
        r = rng.randint(0, 10**9)
        B1 = rng.randint(1, 10**5)
        B2 = (r + B1 - 1) // B1 + rng.randint(0, 10**4)
        W1 = B1 + rng.randint(0, 10**4)
        W2 = B2 + rng.randint(0, 10**4)
        W2D = W1 + W2 + rng.randint(0, 10**6)
        m = rng.randint(1, 10**3)
        Reff = (r + m - 1) // m + rng.randint(0, 10**4)
        Weq = int(Reff ** 0.5) + 1
        while Weq * Weq < Reff:
            Weq += 1
        Weq += rng.randint(0, 10**4)
        big += 1
        if check(r, m, B1, B2, W1, W2, W2D, Reff, Weq):
            bigok += 1
    edges = [
        (0, 1, 0, 0, 0, 0, 0, 0, 0),
        (7, 1, 3, 3, 3, 3, 6, 7, 3),
        (101, 2, 11, 10, 11, 10, 21, 51, 8),
        (1000003, 6, 1001, 1000, 1001, 1000, 2001, 166667, 409),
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

#!/usr/bin/env python3
"""Deterministic independent verifier for ECDLP.R1120.H1.

Checks the two arithmetic conservation clauses over natural numbers:

(a) If 1 <= s, W_iso + W_tgt <= W_tot, and r <= W_tgt^2, then
    W_iso^2 + r <= W_tot^2 and r <= W_tot^2.
(b) If 1 <= s, W_iso + W_tgt <= W_tot, r <= s * W_tgt^2, and s <= W_iso,
    then s^3 + r <= s * W_tot^2 and r <= W_tot^3.

The script performs an exhaustive small-box check plus a fixed-seed
pseudorandom check on a larger box. It prints one JSON object as the final
line of stdout.
"""

import json
import random


def implies_a(r, w_iso, w_tgt, w_tot):
    if not (w_iso + w_tgt <= w_tot and r <= w_tgt * w_tgt):
        return True
    return (w_iso * w_iso + r <= w_tot * w_tot
            and r <= w_tot * w_tot)


def implies_b(r, s, w_iso, w_tgt, w_tot):
    if not (1 <= s and w_iso + w_tgt <= w_tot
            and r <= s * (w_tgt * w_tgt) and s <= w_iso):
        return True
    return (s * s * s + r <= s * (w_tot * w_tot)
            and r <= w_tot * w_tot * w_tot)


def main():
    exhaustive_limit = 10
    exhaustive_count = 0
    violations = []

    for r in range(exhaustive_limit + 1):
        for s in range(exhaustive_limit + 1):
            for w_iso in range(exhaustive_limit + 1):
                for w_tgt in range(exhaustive_limit + 1):
                    for w_tot in range(exhaustive_limit + 1):
                        exhaustive_count += 1
                        if not implies_a(r, w_iso, w_tgt, w_tot):
                            violations.append(
                                ["a", r, s, w_iso, w_tgt, w_tot])
                        if not implies_b(r, s, w_iso, w_tgt, w_tot):
                            violations.append(
                                ["b", r, s, w_iso, w_tgt, w_tot])

    rng = random.Random(20270101)
    random_trials = 50000
    random_limit = 1000
    random_count = 0
    for _ in range(random_trials):
        r = rng.randint(0, random_limit)
        s = rng.randint(0, random_limit)
        w_iso = rng.randint(0, random_limit)
        w_tgt = rng.randint(0, random_limit)
        w_tot = rng.randint(0, random_limit)
        random_count += 1
        if not implies_a(r, w_iso, w_tgt, w_tot):
            violations.append(["a", r, s, w_iso, w_tgt, w_tot])
        if not implies_b(r, s, w_iso, w_tgt, w_tot):
            violations.append(["b", r, s, w_iso, w_tgt, w_tot])

    result = {
        "ok": len(violations) == 0,
        "exhaustive_limit": exhaustive_limit,
        "exhaustive_checked": exhaustive_count,
        "random_checked": random_count,
        "random_limit": random_limit,
        "random_seed": 20270101,
        "violations": len(violations),
    }
    print(json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()

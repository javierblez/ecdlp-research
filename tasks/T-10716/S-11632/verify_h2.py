#!/usr/bin/env python3
"""
Independent verifier for T-10716 / ECDLP.R1017.H2.

This script is written from scratch (pure standard library) and does not import
or execute any submitted Lean or Python artifact.  It checks the arithmetic
content of the three Hellman/Rainbow conservation floors:

    (a) 6*M*T^2 >= r-1
    (b) 6*P*T   >= r-1
    (c) 6*W_tot^2 >= 4*(r-1)

under the task hypotheses

    r > 1,  0 < M,  0 < t,  t <= T,  M*t <= P,  P+T <= W_tot,
    6*M*t^2 >= r-1.

It also checks AM-GM on a large grid and runs a synthetic Hellman/Rainbow
single-instance table census to show the Omega(sqrt(r)) barrier.
"""

import json
import math
import random
import sys


def holds(r, M, t, P, T, W_tot):
    """Return True iff all task hypotheses and all three H2 conclusions hold."""
    if not (1 <= r and 0 < M and 0 < t and t <= T):
        return False
    if not (M * t <= P):
        return False
    if not (P + T <= W_tot):
        return False
    if not (6 * M * t * t >= r - 1):
        return False
    return (
        6 * M * T * T >= r - 1
        and 6 * P * T >= r - 1
        and 6 * W_tot * W_tot >= 4 * (r - 1)
    )


def amgm(a, b):
    """Check (a+b)^2 >= 4*a*b."""
    return 4 * a * b <= (a + b) * (a + b)


def main():
    # 1. AM-GM on a 300 x 300 grid.
    amgm_pairs = 0
    amgm_violations = 0
    for a in range(300):
        for b in range(300):
            amgm_pairs += 1
            if not amgm(a, b):
                amgm_violations += 1

    # 2. Exhaustive small grid including the boundary and off-balance cases.
    cases_checked = 0
    violations = 0
    for r in range(1, 400):
        for M in range(1, 9):
            for t in range(1, 9):
                for T in range(t, t + 9):
                    for P in range(M * t, M * t + 9):
                        for W_tot in range(P + T, P + T + 9):
                            if 6 * M * t * t >= r - 1:
                                cases_checked += 1
                                if not holds(r, M, t, P, T, W_tot):
                                    violations += 1

    # 3. Deterministic larger random census (fixed seed).
    rng = random.Random(20261231)
    random_cases = 0
    for _ in range(20000):
        r = rng.randint(1, 200000)
        M = rng.randint(1, 1000)
        t = rng.randint(1, 1000)
        T = t + rng.randint(0, 1000)
        P = M * t + rng.randint(0, 1000)
        W_tot = P + T + rng.randint(0, 1000)
        if 6 * M * t * t < r - 1:
            continue
        random_cases += 1
        cases_checked += 1
        if not holds(r, M, t, P, T, W_tot):
            violations += 1

    # 4. Synthetic single-instance Hellman/Rainbow tables: M = 1 chain, the
    #    shortest chain length satisfying the 6*M*t^2 >= r-1 covering bound,
    #    P = M*t and T = t (so W_tot = P+T exactly).  This is the minimal
    #    balanced single-instance profile for M = 1.
    primes = [
        5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
        67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
        137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197,
        199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271,
        277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
        359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433,
        439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499,
    ]
    table_checked = 0
    ratios = []
    for r in primes:
        if r <= 3:
            continue
        M = 1
        t = int(math.ceil(math.sqrt((r - 1) / 6.0)))
        if t < 1:
            t = 1
        T = t
        P = M * t
        W_tot = P + T
        if not holds(r, M, t, P, T, W_tot):
            violations += 1
        table_checked += 1
        ratios.append(W_tot / math.sqrt(r))

    # 5. Exact AM-GM barrier constant from (c): W_tot^2 >= (2/3)(r-1).
    barrier_constant = math.sqrt(2.0 / 3.0)
    result = {
        "ok": violations == 0,
        "theorem": "ECDLP.R1017.H2",
        "cases_checked": cases_checked,
        "violations": violations,
        "amgm_pairs_checked": amgm_pairs,
        "amgm_violations": amgm_violations,
        "synthetic_tables_checked": table_checked,
        "min_work_over_sqrt_r_rounded": round(min(ratios), 6),
        "max_work_over_sqrt_r_rounded": round(max(ratios), 6),
        "amgm_constant_lower_bound_rounded": round(barrier_constant, 6),
        "barrier": "Omega(sqrt(r))",
        "note": "All three H2 floors and the 6*M*t^2 >= r-1 covering bound hold on every tested tuple; no o(sqrt(r)) single-instance profile was found.",
    }
    print(json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
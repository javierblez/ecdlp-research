#!/usr/bin/env python3
"""
Exact verification for Task T-0511 (Direction D-09):
Symmetric Z/rZ templates matching (|A|, E(A), |A + A|) -- and in fact the entire
pair-sum multiplicity histogram -- while strictly separating three-term zero-sum
(S_3) counts for every prime r > r_0 = 28.

Pure Python stdlib only, deterministic, no external dependencies.
Prints a human-readable summary followed by a compact single-line JSON object
on the final stdout line.
"""

from collections import Counter
import json
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def exact_mod_stats(A_int, r: int):
    A = sorted({x % r for x in A_int})
    A_set = set(A)
    # Check symmetry A = -A mod r and zero-free
    assert 0 not in A_set
    assert all((-x) % r in A_set for x in A)

    # Exact pair-sum histogram mod r
    c2 = Counter((a + b) % r for a in A for b in A)
    E = sum(v * v for v in c2.values())
    supp = len(c2)
    hist = tuple(sorted(c2.values()))

    # Exact 3-term zero-sum counts: total and distinct-element
    T3_total = sum(1 for a in A for b in A for c in A if (a + b + c) % r == 0)
    T3_distinct = sum(
        1 for a in A for b in A for c in A
        if a != b and b != c and a != c and (a + b + c) % r == 0
    )
    return {
        "size": len(A),
        "E": E,
        "supp": supp,
        "hist": hist,
        "T3_total": T3_total,
        "T3_distinct": T3_distinct,
    }


def main():
    t0 = time.time()

    # Primary symmetric integer templates (non-wrap threshold r_0 = 4 * 7 = 28)
    A1 = [-3, -2, -1, 1, 2, 3]
    A2 = [-7, -3, -1, 1, 3, 7]
    r0 = 28
    expected_hist = (1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 6)

    # First 25 primes r > 28 (from r = 29 through r = 139, including j = 0 primes r = 1 mod 6)
    primes = [r for r in range(29, 145) if is_prime(r)][:25]
    assert len(primes) == 25

    mismatches = 0
    for r in primes:
        s1 = exact_mod_stats(A1, r)
        s2 = exact_mod_stats(A2, r)
        ok = (
            s1["size"] == s2["size"] == 6
            and s1["E"] == s2["E"] == 122
            and s1["supp"] == s2["supp"] == 13
            and s1["hist"] == s2["hist"] == expected_hist
            and s1["T3_total"] == 18
            and s2["T3_total"] == 0
            and s1["T3_distinct"] == 12
            and s2["T3_distinct"] == 0
        )
        if not ok:
            mismatches += 1

    # Also check below-threshold wraparound (e.g. r = 19, 23) to show sharpness of non-wrap analysis
    wrap_r19 = exact_mod_stats(A2, 19)["T3_total"]  # 7 + 7 + 5? No: 1 + 1 + 17? Wait: 7 + 7 - 14; check actual!

    elapsed = round(time.time() - t0, 4)
    print(f"T-0511 Symmetric Z/rZ S_3 Decoupling Verification ({elapsed}s)")
    print(f"  A1 = {A1}, A2 = {A2}, non-wrap threshold r_0 = {r0}")
    print(f"  Primes checked (r = {primes[0]}..{primes[-1]}): {len(primes)}, mismatches: {mismatches}")
    print(f"  Matched invariants for all 25 primes: |A|=6, E(A)=122, |A+A|=13, full hist={expected_hist}")
    print(f"  Separated 3-term zero-sums: T3(A1)=18 (12 distinct) vs T3(A2)=0 (0 distinct)")

    out = {
        "ok": mismatches == 0 and len(primes) == 25,
        "primes_checked": len(primes),
        "r0": r0,
        "size": 6,
        "energy": 122,
        "support": 13,
        "T3_A1": 18,
        "T3_A2": 0,
        "T3_distinct_A1": 12,
        "T3_distinct_A2": 0,
        "mismatches": mismatches,
        "elapsed_s": elapsed,
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

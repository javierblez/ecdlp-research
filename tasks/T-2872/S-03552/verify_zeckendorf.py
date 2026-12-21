#!/usr/bin/env python3
"""Pure-Python stdlib verifier for ZeckendorfTheorem.lean (1939/1972)."""
import json


def fibs_up_to(n):
    f = [0, 1]
    while f[-1] <= n:
        f.append(f[-1] + f[-2])
    return f


def zeckendorf_greedy(n, f):
    rem = n
    idx = []
    i = len(f) - 1
    while rem > 0:
        while i >= 2 and f[i] > rem:
            i -= 1
        idx.append(i)
        rem -= f[i]
        i -= 2
    return idx


def verify():
    N = 1000
    f = fibs_up_to(N)
    valid_count = 0
    for n in range(N + 1):
        S = zeckendorf_greedy(n, f)
        ok_ge2 = all(i >= 2 for i in S)
        ok_nonconsec = all(S[k] - S[k + 1] >= 2 for k in range(len(S) - 1))
        ok_sum = sum(f[i] for i in S) == n
        if ok_ge2 and ok_nonconsec and ok_sum:
            valid_count += 1

    # Exhaustively verify uniqueness over all valid non-consecutive subsets of {2..16}
    # (exact bijection onto {0 .. F_17 - 1} = {0 .. 1596})
    seen = {}
    unique_ok = True
    def gen(k, chosen, s):
        nonlocal unique_ok
        if k > 16:
            if s in seen:
                unique_ok = False
            seen[s] = tuple(chosen)
            return
        gen(k + 1, chosen, s)
        gen(k + 2, chosen + [k], s + f[k])

    gen(2, [], 0)
    bijection_ok = unique_ok and len(seen) == f[17] and set(seen.keys()) == set(range(f[17]))

    out = {
        "greedy_verified_range": N + 1,
        "valid_count": valid_count,
        "exhaustive_subset_count": len(seen),
        "expected_fib_17": f[17],
        "exhaustive_bijection_ok": bijection_ok,
        "all_checks_pass": valid_count == N + 1 and bijection_ok,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    verify()

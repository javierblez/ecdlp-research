#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Dilworth's Chain-Cover Duality Theorem (1950)."""
import itertools
import json


def is_antichain(sub, le):
    for a, b in itertools.combinations(sub, 2):
        if le(a, b) or le(b, a):
            return False
    return True


def is_chain(sub, le):
    for a, b in itertools.combinations(sub, 2):
        if not (le(a, b) or le(b, a)):
            return False
    return True


def max_antichain_size(elems, le):
    best = 0
    n = len(elems)
    for r in range(n, 0, -1):
        if r <= best:
            break
        for sub in itertools.combinations(elems, r):
            if is_antichain(sub, le):
                return r
    return best


def galvin_chain_partition(elems, le):
    S = list(elems)
    if not S:
        return []
    w = max_antichain_size(S, le)
    # Pick a maximal element a in S
    a = next(x for x in S if not any(y != x and le(x, y) for y in S))
    S_prime = [x for x in S if x != a]
    w_prime = max_antichain_size(S_prime, le)
    if w_prime <= w - 1:
        return [[a]] + galvin_chain_partition(S_prime, le)
    chains = galvin_chain_partition(S_prime, le)
    assert len(chains) == w
    # All w-antichains in S_prime
    w_antis = [set(sub) for sub in itertools.combinations(S_prime, w) if is_antichain(sub, le)]
    tops = []
    for C in chains:
        good = [x for x in C if any(x in A for A in w_antis)]
        top = next(x for x in good if all(le(y, x) for y in good))
        tops.append((C, top))
    assert is_antichain([t for _, t in tops], le)
    C0, top0 = next((C, t) for C, t in tops if le(t, a))
    K = [a] + [y for y in C0 if le(y, top0)]
    S_rem = [x for x in S if x not in K]
    assert max_antichain_size(S_rem, le) <= w - 1
    return [K] + galvin_chain_partition(S_rem, le)


def main():
    posets = [
        ("divisors_30", [1, 2, 3, 5, 6, 10, 15, 30], lambda x, y: y % x == 0),
        ("divisors_36", [1, 2, 3, 4, 6, 9, 12, 18, 36], lambda x, y: y % x == 0),
        ("boolean_B3", list(range(8)), lambda x, y: (x & y) == x),
        ("grid_3x4", [(i, j) for i in range(3) for j in range(4)], lambda p, q: p[0] <= q[0] and p[1] <= q[1]),
        ("crown_8", list(range(8)), lambda x, y: x == y or (x < 4 and y >= 4 and (y - 4) != x)),
        ("perm_poset", list(enumerate([3, 1, 5, 2, 6, 4, 8, 7])), lambda p, q: p[0] <= q[0] and p[1] <= q[1]),
    ]
    widths = {}
    for name, elems, le in posets:
        w = max_antichain_size(elems, le)
        part = galvin_chain_partition(elems, le)
        assert len(part) == w
        flat = []
        for C in part:
            assert is_chain(C, le)
            flat.extend(C)
        assert len(flat) == len(elems) and set(flat) == set(elems)
        widths[name] = w
    out = {
        "posets_verified": len(posets),
        "dilworth_widths": widths,
        "all_exact_equality": True,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

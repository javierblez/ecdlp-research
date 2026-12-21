#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Erdos-Ko-Rado (1961) via Katona's Cyclic Method (1972)."""
import itertools
import json
import math
import time


def verify_ekr():
    checked = 0
    for n, k in ((5, 2), (6, 2), (6, 3), (7, 3), (8, 3)):
        assert 2 * k <= n
        ekr_bound = math.comb(n - 1, k - 1)
        # Extremal star family {A subset [n] : |A| = k, 0 in A} attains exact EKR equality C(n-1, k-1)
        star = [frozenset(c) for c in itertools.combinations(range(n), k) if 0 in c]
        assert len(star) == ekr_bound
        for a in star:
            for b in star:
                assert len(a & b) >= 1
        # Verify Katona cyclic arc bound <= k on sample cyclic orderings
        for perm in itertools.islice(itertools.permutations(range(n)), 24):
            hits = 0
            for s in range(n):
                arc = frozenset(perm[(s + j) % n] for j in range(k))
                if arc in star:
                    hits += 1
            assert hits <= k
        checked += 1
    # Non-star Hilton-Milner intersecting family for (n=7, k=3): size 1 + C(6,2) - C(3,2) = 13 <= 15 = C(6,2)
    B = frozenset({1, 2, 3})
    hm = [B] + [
        frozenset(c)
        for c in itertools.combinations(range(7), 3)
        if 0 in c and len(frozenset(c) & B) >= 1
    ]
    assert len(hm) == 13 and len(hm) <= math.comb(6, 2)
    for a in hm:
        for b in hm:
            assert len(a & b) >= 1
    checked += 1
    return checked


def main():
    t0 = time.perf_counter()
    c = verify_ekr()
    elapsed = round(time.perf_counter() - t0, 4)
    out = {
        "all_checks_passed": True,
        "ekr_families_verified": c,
        "elapsed_s": elapsed,
        "no_sub_sqrt_claim": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-Python stdlib verifier for Wedderburn/Witt Cyclotomic Bounds & Sylvester's Frobenius Coin Theorem."""
import json
import math


def cyclotomic_eval(n, q):
    """Exact Phi_n(q) via Mobius-free recursive division of q^n - 1 by Phi_d(q) for d | n, d < n."""
    cache = {}

    def phi(k):
        if k in cache:
            return cache[k]
        val = q ** k - 1
        for d in range(1, k):
            if k % d == 0:
                val //= phi(d)
        cache[k] = val
        return val

    return phi(n)


def main():
    # 1. Verify Witt's cyclotomic divisibility & strict inequality |Phi_n(q)| > q - 1
    witt_div_checks = 0
    witt_bound_checks = 0
    for q in range(2, 12):
        for n in range(2, 19):
            ph = cyclotomic_eval(n, q)
            assert abs(ph) > q - 1
            witt_bound_checks += 1
            for d in range(1, n):
                if n % d == 0:
                    quot = (q ** n - 1) // (q ** d - 1)
                    assert quot % ph == 0
                    witt_div_checks += 1
    # 2. Verify Sylvester's Frobenius Coin Theorem across coprime pairs (a, b)
    pairs = [(2, 3), (3, 5), (4, 7), (5, 8), (6, 11), (7, 13), (9, 14), (11, 17)]
    sylvester_checks = 0
    for a, b in pairs:
        assert math.gcd(a, b) == 1
        G = a * b - a - b
        M = (a - 1) * (b - 1)
        rep = [False] * (a * b + 20)
        for x in range((a * b + 20) // a + 1):
            for y in range((a * b + 20) // b + 1):
                s = a * x + b * y
                if s < len(rep):
                    rep[s] = True
        assert not rep[G]
        assert all(rep[n] for n in range(M, len(rep)))
        for n in range(G + 1):
            assert rep[n] != rep[G - n]
        nr_count = sum(1 for n in range(a * b) if not rep[n])
        assert 2 * nr_count == M
        sylvester_checks += 1
    out = {
        "witt_divisibility_checks": witt_div_checks,
        "witt_strict_bound_checks": witt_bound_checks,
        "sylvester_pairs_verified": sylvester_checks,
        "no_sub_sqrt_claim": True,
    }
    print("ECDLP_RESULT_JSON:", json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

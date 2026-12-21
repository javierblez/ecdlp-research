#!/usr/bin/env python3
"""Pure-Python stdlib verifier for G6TrapCounterEscape.lean."""
import json
import math
import time


def step(g, off, s, r):
    return (g * (s + off)) % r


def main():
    t0 = time.perf_counter()
    primes = [(31, 5), (37, 10), (43, 6), (61, 13), (67, 29), (73, 8)]
    p4_tests = stride_tests = mod_tests = 0
    for r, lam in primes:
        lam2 = (lam * lam) % r
        g6 = [1, r - 1, lam, r - lam, lam2, r - lam2]
        pairs = [(u, v) for u in g6 for v in g6 if (u * v) % r == r - 1]
        offs = [(i * 7 + 3) % r or 1 for i in range(16)]
        for s in range(1, 10):
            for u, v in pairs:
                a, b = offs[4], offs[5]
                x = step(v, b, step(u, a, step(v, b, step(u, a, s, r), r), r), r)
                assert x == s
                p4_tests += 1
                for d in (1, 3, 5, 7):
                    a2, b2 = offs[4], offs[(4 + d) % 16]
                    x2 = step(v, b2, step(u, a2, step(v, b2, step(u, a2, s, r), r), r), r)
                    assert x2 == s
                    stride_tests += 1

    # Check counter-escape period bounds for J in {8, 16, 32, 64} -> L = J - 1
    meta_periods = {}
    for J in (8, 16, 32, 64):
        L = J - 1
        assert L % 2 == 1
        assert math.gcd(2, L) == 1
        meta_periods[str(J)] = {"L": L, "p4_min": 4 * L, "p6_min": 6 * L}
        for e in (1, 2, 3, 4):
            g = math.gcd(e, L)
            req = L // g
            for k in range(1, 2 * L + 1):
                if (k * e) % L == 0:
                    assert k % req == 0 and k >= req
                    mod_tests += 1

    print(json.dumps({
        "ok": True,
        "primes_checked": len(primes),
        "p4_tests": p4_tests,
        "stride_tests": stride_tests,
        "mod_period_tests": mod_tests,
        "meta_periods": meta_periods,
        "verify_s": round(time.perf_counter() - t0, 4),
    }))


if __name__ == "__main__":
    main()

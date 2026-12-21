#!/usr/bin/env python3
"""Pure-Python stdlib verifier for G6HigherTrapBridges.lean."""
import json
import time


def step(g, off, s, r):
    return (g * (s + off)) % r


def main():
    t0 = time.perf_counter()
    primes = [(31, 5), (37, 10), (43, 6), (61, 13), (67, 29), (73, 8), (103, 46), (127, 19)]
    o3_tests = p7_tests = p8_22_tests = p8_33_tests = 0
    for r, lam in primes:
        lam2 = (lam * lam) % r
        assert (lam2 + lam + 1) % r == 0
        g6 = [1, r - 1, lam, r - lam, lam2, r - lam2]
        assert {g for g in g6 if pow(g, 3, r) == 1 and g != 1} == {lam, lam2}
        pairs = [(u, v) for u in g6 for v in g6 if (u * v) % r == r - 1]
        for s in range(1, min(r, 12)):
            a = (3 * s + 1) % r or 1
            b = (5 * s + 2) % r or 1
            c = (9 * s + 4) % r or 1
            # Order-3 single offset + P=7 (2,2)
            for g in (lam, lam2):
                x = step(g, b, step(g, b, step(g, b, s, r), r), r)
                assert x == s
                o3_tests += 1
                s1 = step(r - 1, a, s, r)
                s2 = step(r - 1, a, s1, r)
                s3 = step(g, b, s2, r)
                s4 = step(r - 1, a, s3, r)
                s5 = step(r - 1, a, s4, r)
                s6 = step(g, b, s5, r)
                s7 = step(g, b, s6, r)
                assert s2 == s and s5 == s3 and s7 == s
                p7_tests += 1
            # P=8 (2,2) for all 6 u*v = -1 pairs
            for u, v in pairs:
                s1 = step(u, b, s, r)
                s2 = step(v, c, s1, r)
                s3 = step(r - 1, a, s2, r)
                s4 = step(r - 1, a, s3, r)
                s5 = step(u, b, s4, r)
                s6 = step(v, c, s5, r)
                s7 = step(r - 1, a, s6, r)
                s8 = step(r - 1, a, s7, r)
                assert s4 == s2 and s6 == s and s8 == s
                p8_22_tests += 1
            # P=8 (3,3) triple bounce
            t1 = step(r - 1, c, s, r)
            t2 = step(r - 1, a, t1, r)
            t3 = step(r - 1, a, t2, r)
            t4 = step(r - 1, b, t3, r)
            t5 = step(r - 1, b, t4, r)
            t6 = step(r - 1, c, t5, r)
            t7 = step(r - 1, b, t6, r)
            t8 = step(r - 1, b, t7, r)
            assert t3 == t1 and t5 == t1 and t6 == s and t8 == s
            p8_33_tests += 1

    print(json.dumps({
        "ok": True,
        "primes_checked": len(primes),
        "order3_tests": o3_tests,
        "p7_22_tests": p7_tests,
        "p8_22_tests": p8_22_tests,
        "p8_33_tests": p8_33_tests,
        "verify_s": round(time.perf_counter() - t0, 4),
    }))


if __name__ == "__main__":
    main()

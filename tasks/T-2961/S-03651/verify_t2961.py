#!/usr/bin/env python3
"""Pure-Python stdlib verifier for G6TrapInvolution.lean (algebraic + empirical check
of all 6 u*v=-1 involution pairs and the (-1,-1) cone condition)."""
import json
import time


def in_g6_check(p, lam):
    lam2 = (lam * lam) % p
    g6 = [1, p - 1, lam, p - lam, lam2, p - lam2]
    assert len(set(g6)) == 6
    inv = [g for g in g6 if (g * g) % p == 1]
    assert set(inv) == {1, p - 1}
    pairs = [(u, v) for u in g6 for v in g6 if (u * v) % p == p - 1]
    expected = {
        (1, p - 1), (p - 1, 1),
        (lam, p - lam2), (p - lam2, lam),
        (lam2, p - lam), (p - lam, lam2),
    }
    assert set(pairs) == expected and len(pairs) == 6
    return pairs


def g6_step(g, off, s, r):
    return (g * (s + off)) % r


def main():
    t0 = time.perf_counter()
    primes = [(31, 5), (37, 10), (43, 6), (61, 13), (67, 29), (73, 8), (103, 46), (127, 19)]
    pair_tests = 0
    orbit_22_tests = 0
    orbit_12_tests = 0
    cone_tests = 0
    for r, lam in primes:
        assert (lam * lam + lam + 1) % r == 0
        pairs = in_g6_check(r, lam)
        pair_tests += 1
        # Test all (a, b, c, s) samples for (2,2) and (1,2) closures
        for s in range(1, min(r, 15)):
            a = (3 * s + 1) % r or 1
            b = (7 * s + 2) % r or 1
            c = (11 * s + 5) % r or 1
            # (2,2)
            s1 = g6_step(r - 1, a, s, r)
            s2 = g6_step(r - 1, a, s1, r)
            s3 = g6_step(r - 1, b, s2, r)
            s4 = g6_step(r - 1, a, s3, r)
            s5 = g6_step(r - 1, a, s4, r)
            s6 = g6_step(r - 1, b, s5, r)
            assert s2 == s and s5 == s3 and s6 == s
            orbit_22_tests += 1
            # (1,2) for every u*v = -1 pair
            for u, v in pairs:
                t1 = g6_step(u, a, s, r)
                t2 = g6_step(v, b, t1, r)
                assert t2 == (-s + v * b - a) % r
                t3 = g6_step(u, a, t2, r)
                t4 = g6_step(v, b, t3, r)
                t5 = g6_step(r - 1, c, t4, r)
                t6 = g6_step(r - 1, c, t5, r)
                assert t4 == s and t6 == s
                orbit_12_tests += 1
        # Cone bound test
        M = r // 3
        for a in range(1, r):
            for s in range(1, M):
                s2 = (r - s - a) % r
                if 0 < s2 < M:
                    assert a > r - 2 * M and s + s2 == r - a
                    cone_tests += 1

    dt = round(time.perf_counter() - t0, 4)
    print(json.dumps({
        "ok": True,
        "primes_checked": pair_tests,
        "involution_pairs_per_prime": 6,
        "orbit_22_tests": orbit_22_tests,
        "orbit_12_tests": orbit_12_tests,
        "cone_bound_tests": cone_tests,
        "verify_s": dt,
    }))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib Python 3.12 verifier for Cantor-Zassenhaus odd-char splitting."""
import json
import math
import time


def is_prime(n):
    return n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1))


def main():
    t0 = time.monotonic()
    primes = [p for p in range(3, 100) if is_prime(p)]
    pair_checks = 0
    for p in primes:
        m = (p - 1) // 2
        sq1 = sum(1 for a in range(p) if pow(a, m, p) == 1)
        sqn = sum(1 for a in range(p) if pow(a, m, p) == p - 1)
        assert sq1 == m and sqn == m
        # Exhaustive separation count for sample distinct pairs (r1, r2)
        for r1 in range(min(p, 5)):
            for r2 in range(r1 + 1, min(p, 6)):
                unsep = sum(1 for s in range(p) if pow((r1 - s) % p, m, p) == pow((r2 - s) % p, m, p))
                sep = p - unsep
                assert unsep == m - 1
                assert sep == m + 2
                assert 2 * sep > p
                pair_checks += 1

    # Also test extension fields F_{p^2} for p in {3, 5, 7} (q = 9, 25, 49)
    ext_checks = 0
    for p, nr in ((3, 2), (5, 2), (7, 3)):
        q = p * p
        m = (q - 1) // 2
        elems = [(a, b) for a in range(p) for b in range(p)]

        def mul(x, y):
            return ((x[0] * y[0] + nr * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

        def sub(x, y):
            return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)

        def fpow(x, e):
            res = (1, 0)
            b = x
            while e > 0:
                if e & 1:
                    res = mul(res, b)
                b = mul(b, b)
                e >>= 1
            return res

        sq1 = sum(1 for a in elems if fpow(a, m) == (1, 0))
        sqn = sum(1 for a in elems if fpow(a, m) == (p - 1, 0))
        assert sq1 == m and sqn == m
        for r1, r2 in (((0, 0), (1, 0)), ((1, 0), (0, 1)), ((1, 1), (2, 1))):
            unsep = sum(1 for s in elems if fpow(sub(r1, s), m) == fpow(sub(r2, s), m))
            assert unsep == m - 1 and (q - unsep) == m + 2
            ext_checks += 1

    out = {
        "ok": True,
        "odd_primes_checked": len(primes),
        "prime_pair_checks": pair_checks,
        "ext_pair_checks": ext_checks,
        "exact_formula_unsep": "(q-3)/2",
        "exact_formula_sep": "(q+3)/2",
        "verify_s": round(time.monotonic() - t0, 4),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000
    print(js)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Verify exact 6 sextic-twist Frobenius traces and sum-of-squares = 12*p on j=0 curves over F_p (p = 1 mod 6)."""
def count_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

def prim_root(p):
    phi = p - 1
    facs = set()
    m = phi; d = 2
    while d * d <= m:
        while m % d == 0: facs.add(d); m //= d
        d += 1
    if m > 1: facs.add(m)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g

primes = [103, 127, 151, 163, 193, 211, 223, 241, 271, 307]
for p in primes:
    assert p % 6 == 1
    g = prim_root(p)
    traces = [p + 1 - count_j0(p, pow(g, k, p)) for k in range(6)]
    assert sum(traces) == 0, f"p={p}: trace sum != 0"
    assert sum(tr * tr for tr in traces) == 12 * p, f"p={p}: sum(t^2) != 12p"
    # Verify exact 4*p = t^2 + 3*y^2 matches the 6 scaled traces
    t0 = traces[0]
    rem = 4 * p - t0 * t0
    assert rem % 3 == 0
    import math
    y0 = math.isqrt(rem // 3)
    assert 3 * y0 * y0 == rem
    expected = sorted([2 * t0, -2 * t0, t0 + 3 * y0, t0 - 3 * y0, -t0 + 3 * y0, -t0 - 3 * y0])
    assert sorted(2 * tr for tr in traces) == expected, f"p={p}: sextic trace multiset mismatch"

print(f"PASS: All 6 sextic-twist Frobenius traces & moments verified on {len(primes)}/{len(primes)} primes p = 1 (mod 6)")

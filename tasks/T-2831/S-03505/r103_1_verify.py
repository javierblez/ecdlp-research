#!/usr/bin/env python3
"""Pure-Python stdlib verifier for T-0104:R103.1 (GLV lattice decomposition exactness)."""
import json
import math
import random


def glv_short_basis(r, lam):
    """Euclidean algorithm short basis for {(x, y) : x + lam*y = 0 mod r}."""
    r0, t0 = r, 0
    r1, t1 = lam % r, 1
    bound = math.isqrt(r)
    while r1 > bound:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    v1 = (r1, -t1)
    q = r0 // r1
    r2, t2 = r0 - q * r1, t0 - q * t1
    if r0 * r0 + t0 * t0 <= r2 * r2 + t2 * t2:
        v2 = (r0, -t0)
    else:
        v2 = (r2, -t2)
    return v1, v2


def main():
    rng = random.Random(1031)
    # 10 prime orders r = 1 mod 3 with cube roots of unity lam^2 + lam + 1 = 0 mod r
    primes = []
    cand = 100003
    while len(primes) < 10:
        if cand % 3 == 1 and all(cand % d != 0 for d in range(2, math.isqrt(cand) + 1)):
            # find nontrivial cube root of unity
            for g in range(2, 50):
                lam = pow(g, (cand - 1) // 3, cand)
                if lam != 1 and (lam * lam + lam + 1) % cand == 0:
                    primes.append((cand, lam))
                    break
        cand += 6

    total_decomps = 0
    for r, lam in primes:
        v1, v2 = glv_short_basis(r, lam)
        assert (v1[0] + lam * v1[1]) % r == 0
        assert (v2[0] + lam * v2[1]) % r == 0
        det = v1[0] * v2[1] - v1[1] * v2[0]
        assert det != 0
        for _ in range(50):
            k = rng.randrange(1, r)
            # Babai nearest-plane rounding: b1 = round(k*v2_2 / det), b2 = round(-k*v1_2 / det)
            b1 = round(k * v2[1] / det)
            b2 = round(-k * v1[1] / det)
            k1 = k - b1 * v1[0] - b2 * v2[0]
            k2 = -b1 * v1[1] - b2 * v2[1]
            assert (k1 + lam * k2 - k) % r == 0
            total_decomps += 1

    print(json.dumps({
        "step": "R103.1",
        "primes_tested": len(primes),
        "total_decompositions": total_decomps,
        "all_exact_mod_r": True,
    }, indent=2))


if __name__ == "__main__":
    main()

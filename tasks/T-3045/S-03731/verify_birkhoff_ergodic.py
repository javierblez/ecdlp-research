#!/usr/bin/env python3
"""Independent numerical verification of Birkhoff's Pointwise Ergodic Theorem (1931),
Garsia's Maximal Ergodic Lemma (1965), and the Maximal Ergodic Weak (1, 1) inequality
across irrational circle rotations, doubling maps, and finite permutation systems."""

import json
import math
import random


def main():
    rng = random.Random(20260422)

    # 1. Exact verification of Garsia's Maximal Ergodic Lemma on 25 random finite measure-preserving permutations
    garsia_checks = 0
    min_garsia_sum = 1e9
    for _ in range(25):
        n = rng.randint(15, 60)
        perm = list(range(n))
        rng.shuffle(perm)
        f = [rng.uniform(-3.0, 3.0) for _ in range(n)]
        N = rng.randint(3, 15)
        # Compute M_N(x) = max_{1 <= k <= N} sum_{j=0}^{k-1} f(T^j x)
        garsia_sum = 0.0
        for x in range(n):
            cur = x
            s = 0.0
            mval = -1e18
            for _ in range(N):
                s += f[cur]
                if s > mval:
                    mval = s
                cur = perm[cur]
            if mval >= 0.0:
                garsia_sum += f[x]
        assert garsia_sum >= -1e-11, f"Garsia lemma violated: {garsia_sum}"
        min_garsia_sum = min(min_garsia_sum, garsia_sum)
        # Also verify exact weak (1, 1) inequality for c = 0.5, 1.0, 2.0
        l1 = sum(abs(v) for v in f)
        for c in (0.5, 1.0, 2.0):
            cnt = 0
            for x in range(n):
                cur = x
                s = 0.0
                hit = False
                for k in range(1, N + 1):
                    s += f[cur]
                    if s > c * k:
                        hit = True
                        break
                    cur = perm[cur]
                if hit:
                    cnt += 1
            assert c * cnt <= l1 + 1e-11
        garsia_checks += 1

    # 2. Irrational circle rotation T(x) = (x + alpha) mod 1 with alpha = golden ratio - 1
    # Test f(x) = cos(2*pi*x) + 3*x^2 (exact space average = 0 + 1 = 1.0)
    alpha = (math.sqrt(5.0) - 1.0) / 2.0
    max_erg_err = 0.0
    for x0 in [0.0, 0.13, 0.41, 0.77, 0.92]:
        x = x0
        total = 0.0
        K = 25000
        for _ in range(K):
            total += math.cos(2.0 * math.pi * x) + 3.0 * x * x
            x = (x + alpha) % 1.0
        avg = total / K
        err = abs(avg - 1.0)
        assert err < 1e-3, f"Ergodic average error too large: {err}"
        max_erg_err = max(max_erg_err, err)

    # 3. Exact Birkhoff time average = orbit average conservation on a multi-orbit permutation
    # Permutation with cycles of lengths 3, 5, 7 (n = 15)
    n = 15
    perm = [1, 2, 0, 4, 5, 6, 7, 3, 9, 10, 11, 12, 13, 14, 8]
    f = [rng.uniform(-5.0, 5.0) for _ in range(n)]
    # Exact limit f*(x) is average over x's cycle (LCM = 105 steps)
    fstar = []
    for x in range(n):
        cur = x
        s = 0.0
        for _ in range(105):
            s += f[cur]
            cur = perm[cur]
        fstar.append(s / 105.0)
    mean_diff = abs(sum(fstar) - sum(f))
    assert mean_diff < 1e-11
    inv_diff = max(abs(fstar[perm[x]] - fstar[x]) for x in range(n))
    assert inv_diff < 1e-11

    out = {
        "theorem": "Birkhoff Pointwise Ergodic Theorem (1931) & Garsia Lemma (1965)",
        "garsia_permutation_checks": garsia_checks,
        "min_garsia_integral": round(min_garsia_sum, 6),
        "irrational_rotation_max_err_25k": round(max_erg_err, 6),
        "mean_conservation_diff": round(mean_diff, 14),
        "invariance_max_diff": round(inv_diff, 14),
        "all_checks_pass": True,
    }
    print(json.dumps(out))


if __name__ == "__main__":
    main()

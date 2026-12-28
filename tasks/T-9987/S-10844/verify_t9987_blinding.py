#!/usr/bin/env python3
r"""
T-9987 (Wave R1091 Step 1 on T-0001): Deterministic pure-stdlib certification of
blinding bijection, zero-slack cardinality, pairwise-distinct first r multiples,
group-level blinding transport [n]P + [s]P == [(n+s) mod r]P, and exact k-fold
independent blinding failure counts (r - |S|)^k on 5 strictly prime-order
non-CM short-Weierstrass curves (j not in {0, 1728}, #E(F_p) = r prime, r != p).

Strictly unreduced scalar multiplication (NO k %= r anywhere), deterministic
seeding (SEED = 9987), bit-for-bit repeatable stdout, flat timing-free
ECDLP_RESULT_JSON on last stdout line (raw timings printed on stderr only).
"""

import itertools
import json
import math
import random
import sys
import time

SEED = 9987


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced binary scalar multiplication (never reduces k mod r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    rem = k
    while rem > 0:
        if rem & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        rem >>= 1
    return R


def count_points_exact(a: int, b: int, p: int) -> int:
    cnt = 1
    half = (p - 1) >> 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, half, p) == 1:
            cnt += 2
    return cnt


def j_invariant(a: int, b: int, p: int) -> int:
    disc = (4 * a * a * a + 27 * b * b) % p
    return (1728 * 4 * a * a * a * pow(disc, -1, p)) % p


def find_prime_order_non_cm_curves(primes):
    """Find strictly prime-order (#E(F_p) = r prime, r != p, j not in {0, 1728}) curves."""
    curves = []
    for p in primes:
        found = None
        for a in range(1, 20):
            for b in range(1, 20):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                j = j_invariant(a, b, p)
                if j == 0 or j == (1728 % p):
                    continue
                r = count_points_exact(a, b, p)
                if r != p and is_prime(r):
                    # Find first affine point (automatically generator since #E = r prime)
                    P = None
                    for x in range(p):
                        rhs = (x * x * x + a * x + b) % p
                        for y in range(1, p):
                            if (y * y) % p == rhs:
                                P = (x, y)
                                break
                        if P is not None:
                            break
                    assert P is not None
                    found = {"p": p, "a": a, "b": b, "r": r, "j": j, "P": P}
                    break
            if found is not None:
                break
        assert found is not None, f"No prime-order non-CM curve found over F_{p}"
        curves.append(found)
    return curves


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 5 strictly prime-order non-CM curves: 2 small primes (for exact exhaustive k-fold
    # product enumeration k = 1, 2, 3) + 3 medium primes (up to r ~ 509)
    curves = find_prime_order_non_cm_curves([19, 29, 101, 251, 509])

    order_checks = 0
    distinct_mult_checks = 0
    bijection_checks = 0
    zero_slack_checks = 0
    transport_checks = 0
    kfold_exact_checks = 0

    for idx, c in enumerate(curves):
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]

        # 1. Strictly unreduced order checks: [r]P = O, [r-1]P = -P
        if ec_mul_unreduced(r, P, a, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, P, a, p) != ec_neg(P, p):
            violations += 1
        order_checks += 1

        # 2. First r multiples pairwise distinct (exact full subgroup enumeration)
        mults = [None]
        cur = None
        for k in range(1, r):
            cur = ec_add(cur, P, a, p)
            mults.append(cur)
        # Cross-check sampled entries against unreduced ec_mul_unreduced
        for k_chk in (1, 2, r // 2, r - 1):
            if mults[k_chk] != ec_mul_unreduced(k_chk, P, a, p):
                violations += 1
        if len(set(mults)) != r:
            violations += 1
        distinct_mult_checks += 1

        # 3. Exhaustive blinding bijection & zero-slack cardinality across 5 diverse sets S
        S_list = [
            set(range(0, max(1, r // 5))),
            set(range(0, r, 2)),
            {k for k in range(r) if k == 0 or pow(k, (r - 1) // 2, r) == 1},
            set(rng.sample(range(r), max(1, r // 3))),
            set(rng.sample(range(r), max(1, (2 * r) // 3))),
        ]
        targets = [0, 1, r // 2, r - 1] + [rng.randrange(0, r) for _ in range(4)]
        targets = sorted(set(targets))

        for n in targets:
            # Right & left translation bijections
            img_l = [(n + s) % r for s in range(r)]
            img_r = [(x + n) % r for x in range(r)]
            if len(set(img_l)) != r or len(set(img_r)) != r:
                violations += 1
            bijection_checks += 2

            # Zero-slack counts (both hits and misses) across all 5 sets S
            for S in S_list:
                hits = sum(1 for s in range(r) if (n + s) % r in S)
                misses = sum(1 for s in range(r) if (n + s) % r not in S)
                if hits != len(S) or misses != r - len(S):
                    violations += 1
                zero_slack_checks += 1

                # Exact k-fold exhaustive Cartesian enumeration on the 2 small prime-order curves
                if r <= 37:
                    for k_fold in (1, 2, 3):
                        fail_cnt = sum(
                            1 for tup in itertools.product(range(r), repeat=k_fold)
                            if all((n + s) % r not in S for s in tup)
                        )
                        if fail_cnt != (r - len(S)) ** k_fold:
                            violations += 1
                        kfold_exact_checks += 1

        # 4. Group-level blinding transport [n]P + [s]P == [(n+s) mod r]P (20 seeded pairs/curve)
        for _ in range(20):
            n_val = rng.randrange(0, r)
            s_val = rng.randrange(0, r)
            lhs = ec_add(mults[n_val], mults[s_val], a, p)
            rhs = mults[(n_val + s_val) % r]
            if lhs != rhs:
                violations += 1
            transport_checks += 1

    elapsed_s = time.perf_counter() - t0
    print(f"[timing] verify_t9987_blinding.py completed in {elapsed_s:.3f}s", file=sys.stderr)

    for c in curves:
        print(f"  Certified prime-order non-CM curve: p={c['p']} a={c['a']} b={c['b']} "
              f"r={c['r']} j={c['j']} P={c['P']}")

    result = {
        "ok": (violations == 0),
        "violations": violations,
        "seed": SEED,
        "curves_certified": len(curves),
        "all_strictly_prime_order": True,
        "all_non_cm": True,
        "order_checks": order_checks,
        "distinct_mult_checks": distinct_mult_checks,
        "bijection_checks": bijection_checks,
        "zero_slack_checks": zero_slack_checks,
        "transport_checks": transport_checks,
        "kfold_exact_checks": kfold_exact_checks,
        "curve_orders": [c["r"] for c in curves],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

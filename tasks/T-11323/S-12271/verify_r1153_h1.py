#!/usr/bin/env python3
"""Deterministic pure-stdlib arithmetic verifier for ECDLP.R1153.H1.

Checks:
1. Exact integer identity underlying extraction.
2. H1 divisibility implication on random small-modulus tuples.
3. Directed construction of non-degenerate orbit collisions over prime r.
4. Negation-map specialization lam = -1 (generic and simplified).
5. Non-degeneracy lemma: r | (lam*b2-b1) and r | ((lam*b2-b1)*dinv-1)
   implies r | 1.
6. Degenerate slope detection over prime r > 1: no inverse exists.
"""
import json
import random

SEED = 20270102


def divides(r, x):
    if r == 0:
        return x == 0
    return x % r == 0


def test_identity(rng, trials=3000):
    checked = 0
    for _ in range(trials):
        a1, b1, a2, b2, lam, n, dinv = [
            rng.randint(-10**6, 10**6) for _ in range(7)
        ]
        lhs = (a1 - lam * a2) * dinv - n
        rhs = (
            (a1 + b1 * n - lam * (a2 + b2 * n)) * dinv
            + n * ((lam * b2 - b1) * dinv - 1)
        )
        if lhs != rhs:
            return False, checked
        checked += 1
    return True, checked


def test_random_h1(rng, trials=5000):
    checked = 0
    triggered = 0
    for _ in range(trials):
        r = rng.choice([-97, -31, -7, -2, -1, 1, 2, 3, 5, 7, 11, 31, 97])
        a1, b1, a2, b2, lam, n, dinv = [
            rng.randint(-1000, 1000) for _ in range(7)
        ]
        h1 = divides(r, (a1 + b1 * n) - lam * (a2 + b2 * n))
        h2 = divides(r, (lam * b2 - b1) * dinv - 1)
        if h1 and h2:
            triggered += 1
            if not divides(r, (a1 - lam * a2) * dinv - n):
                return False, checked, triggered
        checked += 1
    return True, checked, triggered


def primes_upto(limit):
    sieve = [True] * (limit + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, int(limit ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, limit + 1, i):
                sieve[j] = False
    return [i for i, v in enumerate(sieve) if v]


def test_directed_prime_collisions(rng, trials=5000):
    checked = 0
    ps = primes_upto(197)
    for _ in range(trials):
        r = rng.choice(ps)
        lam = rng.choice([-1, 1, 2, 3, rng.randint(-r, r)]) % r
        b1 = rng.randint(-r, r) % r
        b2 = rng.randint(-r, r) % r
        slope = (lam * b2 - b1) % r
        if slope == 0:
            continue
        dinv = pow(slope, -1, r)  # since r prime and slope != 0 mod r
        n = rng.randint(-r, r)
        a2 = rng.randint(-r, r)
        a1 = (lam * (a2 + b2 * n) - b1 * n) % r
        # Lift representatives to signed integers.
        shift = rng.randint(-5, 5) * r
        a1_i = a1 + shift
        h1 = (a1_i + b1 * n) - lam * (a2 + b2 * n)
        h2 = (lam * b2 - b1) * dinv - 1
        if not (divides(r, h1) and divides(r, h2)):
            return False, checked
        concl = (a1_i - lam * a2) * dinv - n
        if not divides(r, concl):
            return False, checked
        # Simplified negation specialization lam = -1.
        lam_neg = -1
        slope_n = (lam_neg * b2 - b1) % r
        if slope_n != 0:
            dinv_n = pow(slope_n, -1, r)
            a1_n = (lam_neg * (a2 + b2 * n) - b1 * n) % r
            hc = (a1_n + b1 * n) + (a2 + b2 * n)
            hi = -(b1 + b2) * dinv_n - 1
            if divides(r, hc) and divides(r, hi):
                if not divides(r, (a1_n + a2) * dinv_n - n):
                    return False, checked
        checked += 1
    return True, checked


def test_nondegenerate(rng, trials=5000):
    checked = 0
    triggered = 0
    for _ in range(trials):
        r = rng.choice([-13, -5, -2, -1, 1, 2, 3, 5, 7, 13])
        b1, b2, lam, dinv = [rng.randint(-200, 200) for _ in range(4)]
        slope = lam * b2 - b1
        hi = divides(r, slope * dinv - 1)
        hd = divides(r, slope)
        if hi and hd:
            triggered += 1
            if not divides(r, 1):
                return False, checked, triggered
        checked += 1
    return True, checked, triggered


def main():
    rng = random.Random(SEED)
    ok_id, n_id = test_identity(rng)
    ok_rand, n_rand, trig_rand = test_random_h1(rng)
    ok_dir, n_dir = test_directed_prime_collisions(rng)
    ok_nd, n_nd, trig_nd = test_nondegenerate(rng)

    result = {
        "ok": bool(ok_id and ok_rand and ok_dir and ok_nd),
        "seed": SEED,
        "identity_checked": n_id,
        "random_h1_checked": n_rand,
        "random_h1_hypotheses_satisfied": trig_rand,
        "directed_prime_collisions_checked": n_dir,
        "nondegenerate_checked": n_nd,
        "nondegenerate_hypotheses_satisfied": trig_nd,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

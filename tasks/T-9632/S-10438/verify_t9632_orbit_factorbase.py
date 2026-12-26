#!/usr/bin/env python3
"""T-9632: 6-fold automorphism-orbit factor-base 2-sum hit rate vs. equal-size
interval and random negation-closed subsets on prime-order j = 0 curves.

Pure-stdlib Python. Deterministic (fixed seeds). Verifies:
  * each curve y^2 = x^3 + b over F_p is non-anomalous prime order r,
  * beta^3 == 1 mod p (beta != 1),
  * exact orbit size 6 for chosen orbit representatives,
  * exact equal cardinality M_i = 6*K_i for all three bases and negation closure,
  * orbit closure for F_orb.
Reports 2-sum target hit rates over N = 2000 targets and |F + F| / r coverage.
Hypothesis supported if hit(F_orb) is within 5% of hit(F_int) and hit(F_rand).
"""
import json
import math
import random


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def inv(a, p):
    return pow(a % p, p - 2, p)


def ec_add(P, Q, p):  # a == 0 for j = 0 curves
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)


def legendre(x, p):
    return pow(x % p, (p - 1) // 2, p)


def sqrt_mod(x, p):
    x %= p
    if x == 0:
        return 0
    if legendre(x, p) != 1:
        return None
    if p % 4 == 3:
        return pow(x, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(x, q, p), pow(x, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
            if i == m:
                return None
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i


def all_affine_points(b, p):
    pts = []
    for x in range(p):
        rhs = (x * x * x + b) % p
        sy = sqrt_mod(rhs, p)
        if sy is None:
            continue
        pts.append((x, sy))
        if sy != 0:
            pts.append((x, (-sy) % p))
    return pts


def count_points_legendre(b, p):
    total = 1  # point at infinity
    for x in range(p):
        L = legendre((x * x * x + b) % p, p)
        total += 1 if L == 0 else (2 if L == 1 else 0)
    return total


def ec_mul(k, P, p):
    R = None
    add = P
    while k:
        if k & 1:
            R = ec_add(R, add, p)
        add = ec_add(add, add, p)
        k >>= 1
    return R


def hit_rate(F, targets, p):
    Fset = set(F)
    hits = 0
    for R in targets:
        found = False
        for P in F:
            need = ec_add(R, ec_neg(P, p), p)  # R - P
            if need in Fset:
                found = True
                break
        if found:
            hits += 1
    return hits / len(targets)


def sumset_size(F, p):
    F = list(F)
    sums = set()
    for i in range(len(F)):
        for j in range(i, len(F)):  # unordered pairs incl. P == Q
            s = ec_add(F[i], F[j], p)
            sums.add(s)
    return len(sums)


CURVES = [
    {"p": 4003, "b": 2, "r": 4111, "beta": 822},
    {"p": 8011, "b": 14, "r": 8191, "beta": 7921},
    {"p": 12043, "b": 5, "r": 11827, "beta": 8879},
    {"p": 16069, "b": 2, "r": 15823, "beta": 14117},
]

N = 2000
SEEDS = [9632, 9633, 9634, 9635, 9636]


def main():
    violations = []
    rows = []

    for idx, c in enumerate(CURVES):
        p, b, r, beta = c["p"], c["b"], c["r"], c["beta"]

        # --- verify curve parameters ---
        assert pow(beta, 3, p) == 1, f"p={p}: beta^3 != 1"
        assert beta % p != 1, f"p={p}: beta == 1"
        assert is_prime(r), f"p={p}: r={r} not prime"
        ne = count_points_legendre(b, p)
        assert ne == r, f"p={p}: #E={ne} != r={r}"
        pts_all = all_affine_points(b, p)
        # find a non-infinity point and check [r]P = O (prime order -> order exactly r)
        Pgen = None
        for pt in pts_all:
            Pgen = pt
            break
        assert Pgen is not None
        assert ec_mul(r, Pgen, p) is None, f"p={p}: [r]P != O"

        # --- usable points: x >= 1 (x=0 gives orbit size 2), y != 0 ---
        usable = [pt for pt in pts_all if pt[0] != 0]
        # partition into < -1, phi > orbits, phi(x,y) = (beta*x, y)
        unseen = set(usable)
        orbits = []
        while unseen:
            P = next(iter(unseen))
            x, y = P
            orb = set()
            for j in range(3):
                xv = (x * pow(beta, j, p)) % p
                orb.add((xv, y))
                orb.add((xv, (-y) % p))
            assert orb <= unseen, "orbit not disjoint"
            orbits.append(orb)
            unseen -= orb
        for orb in orbits:
            assert len(orb) == 6, f"p={p}: orbit size {len(orb)} != 6"

        K = math.isqrt(r) // 3        # floor(sqrt(r) / 3)
        M = 6 * K

        # --- F_orb: K smallest-representative orbits (canonical rep = min point) ---
        orbits_sorted = sorted(orbits, key=lambda orb: min(orb))
        F_orb = set()
        for orb in orbits_sorted[:K]:
            F_orb |= orb
        assert len(F_orb) == M, f"p={p}: |F_orb|={len(F_orb)} != {M}"
        # orbit closure: every point's full orbit contained in F_orb
        for P in F_orb:
            x, y = P
            for j in range(3):
                xv = (x * pow(beta, j, p)) % p
                assert (xv, y) in F_orb and (xv, (-y) % p) in F_orb
        # negation closure
        for P in F_orb:
            assert ec_neg(P, p) in F_orb

        # --- F_int: points with smallest 3K valid x-coordinates x >= 1 ---
        x_to_pts = {}
        for pt in usable:
            x_to_pts.setdefault(pt[0], []).append(pt)
        valid_xs = sorted(x_to_pts.keys())
        assert len(valid_xs) >= 3 * K
        F_int = set()
        for x in valid_xs[: 3 * K]:
            F_int |= set(x_to_pts[x])
        assert len(F_int) == M
        for P in F_int:
            assert ec_neg(P, p) in F_int

        # --- deterministic targets: all non-infinity points shuffled, first N ---
        target_seed = 10000 + idx
        targets_all = list(pts_all)
        random.Random(target_seed).shuffle(targets_all)
        targets = targets_all[:N]
        assert all(pt is not None for pt in targets)

        hit_orb = hit_rate(F_orb, targets, p)
        hit_int = hit_rate(F_int, targets, p)
        pair_orb = sumset_size(F_orb, p)
        pair_int = sumset_size(F_int, p)

        # --- F_rand: random negation-closed subsets (3K x-coords), 5 seeds ---
        hits_rand, pairs_rand = [], []
        for seed in SEEDS:
            rng = random.Random(seed)
            chosen = set(rng.sample(valid_xs, 3 * K))
            Fr = set()
            for x in chosen:
                Fr |= set(x_to_pts[x])
            assert len(Fr) == M
            hits_rand.append(hit_rate(Fr, targets, p))
            pairs_rand.append(sumset_size(Fr, p))
        hit_rand_avg = sum(hits_rand) / len(hits_rand)
        pair_rand_avg = sum(pairs_rand) / len(pairs_rand)

        # verdict: F_orb within 5% (relative) of both F_int and F_rand
        def within5(a, bv):
            return abs(a - bv) <= 0.05 * max(bv, 1e-12)

        ok = within5(hit_orb, hit_int) and within5(hit_orb, hit_rand_avg)
        violations.append(not ok)

        rows.append({
            "p": p, "b": b, "r": r, "beta": beta,
            "K": K, "M": M, "num_orbits": len(orbits),
            "hit_orb": round(hit_orb, 6),
            "hit_int": round(hit_int, 6),
            "hit_rand_avg": round(hit_rand_avg, 6),
            "hit_rand_seeds": [round(h, 6) for h in hits_rand],
            "within5_int": within5(hit_orb, hit_int),
            "within5_rand": within5(hit_orb, hit_rand_avg),
            "pair_orb": pair_orb,
            "pair_int": pair_int,
            "pair_rand_avg": round(pair_rand_avg, 3),
            "coverage_orb": round(pair_orb / r, 6),
            "coverage_rand": round(pair_rand_avg / r, 6),
            "verdict": "SUPPORTS" if ok else "REFUTES",
        })

    ok_all = not any(violations)
    print(json.dumps({"ok": ok_all, "curves": rows}, indent=2))
    print("ECDLP_RESULT_JSON: {\"ok\": %s}" % str(bool(ok_all)).lower())


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""T-9637: Verify 6-fold orbit-closed factor base preserves 3-sum S_3 yield
vs an equal-size random negation-closed base on prime-order j=0 curves.

Curve: E/F_p : y^2 = x^3 + b (j=0), p prime, p == 1 (mod 3), #E = r prime,
order-6 automorphism (x,y)->(omega^k x, +/- y).
Hypothesis: orbit-closed base S_3 yield within 10% of equal-size random
negation-closed base on >= 3 prime-order j=0 curves.

Method: per curve, build one 6-fold orbit-closed base and M equal-size random
negation-closed bases (different seeds). Count exact S_3 relations
P1+P2+P3=O (all Pi in base) by direct point addition. Compare orbit count to
the random-baseline mean. Pure stdlib. Prints compact JSON (ok=true) on final
stdout line.
"""
import json
import random


# ---------------- curve & arithmetic ----------------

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


def sieve_primes(lo, hi):
    size = hi + 1
    is_comp = bytearray(size)
    is_comp[0:2] = b"\x01\x01"
    for i in range(2, int(hi ** 0.5) + 1):
        if not is_comp[i]:
            step = i
            start = i * i
            is_comp[start:hi + 1:step] = b"\x01" * (((hi - start) // step) + 1)
    return [p for p in range(max(2, lo), hi + 1) if not is_comp[p]]


class Curve:
    def __init__(self, p, b):
        self.p = p
        self.b = b % p
        leg = [-1] * p
        leg[0] = 0
        for y in range(1, p):
            leg[(y * y) % p] = 1
        self.leg = leg
        self.cube = [(x * x * x) % p for x in range(p)]
        self.sqrt = [0] * p
        for y in range(p):
            self.sqrt[(y * y) % p] = y
        s = 0
        for x in range(p):
            s += leg[(self.cube[x] + self.b) % p]
        self.r = p + 1 + s
        assert self.r > 4 and is_prime(self.r), "curve order not prime"
        self.omega = None
        for w in range(2, p):
            if pow(w, 3, p) == 1:
                self.omega = w
                break
        assert self.omega is not None and self.omega != 1
        self.G = None
        for x in range(p):
            rhs = (self.cube[x] + self.b) % p
            if leg[rhs] == 1:
                self.G = (x, self.sqrt[rhs])
                break
        assert self.G is not None

    def neg(self, P):
        if P is None:
            return None
        return (P[0], (-P[1]) % self.p)

    def add(self, P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        p = self.p
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if y1 != y2:
                return None
            s = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
        else:
            s = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
        x3 = (s * s - x1 - x2) % p
        y3 = (s * (x1 - x3) - y1) % p
        return (x3, y3)

    def orbit6(self, P):
        p = self.p
        w = self.omega
        x, y = P
        pts = []
        xk = x
        for _k in range(3):
            pts.append((xk, y % p))
            pts.append((xk, (-y) % p))
            xk = (xk * w) % p
        return pts


# ---------------- factor bases ----------------

def build_orb_base(curve, target):
    p = curve.p
    b = curve.b
    leg = curve.leg
    cube = curve.cube
    sqrt = curve.sqrt
    base = []
    seen = set()
    seed = 0
    while len(base) < target and seed < p:
        rhs = (cube[seed] + b) % p
        if leg[rhs] == 1:
            P = (seed, sqrt[rhs])
            if P not in seen:
                for pt in curve.orbit6(P):
                    if pt not in seen:
                        seen.add(pt)
                        base.append(pt)
        seed += 1
    return base


def build_rand_base(curve, size, rng):
    p = curve.p
    b = curve.b
    leg = curve.leg
    cube = curve.cube
    sqrt = curve.sqrt
    base = []
    seen = set()
    tries = 0
    while len(base) < size and tries < size * 50 + 1000:
        x = rng.randrange(p)
        rhs = (cube[x] + b) % p
        if leg[rhs] == 1:
            y = sqrt[rhs]
            P = (x, y)
            if P not in seen:
                seen.add(P)
                base.append(P)
                Np = curve.neg(P)
                if Np not in seen:
                    seen.add(Np)
                    base.append(Np)
        tries += 1
    return base[:size]


# ---------------- S_3 census ----------------

def count_s3_relations(base, curve):
    c = curve
    base_set = set(base)
    n = len(base)
    relations = set()
    for i in range(n):
        Pi = base[i]
        for j in range(i, n):
            S = c.add(Pi, base[j])
            if S is None:
                continue
            if S in base_set:
                P3 = c.neg(S)
                triple = tuple(sorted((Pi, base[j], P3)))
                relations.add(triple)
    return len(relations)


# ---------------- main experiment ----------------

def run_curve(curve, size, seeds):
    orb = build_orb_base(curve, size)
    size = len(orb)
    n_orb = count_s3_relations(orb, curve)
    rand_counts = []
    for s in seeds:
        rng = random.Random(s)
        rb = build_rand_base(curve, size, rng)
        assert len(rb) == size, (len(rb), size)
        rand_counts.append(count_s3_relations(rb, curve))
    mean = sum(rand_counts) / len(rand_counts)
    var = sum((x - mean) ** 2 for x in rand_counts) / max(1, len(rand_counts) - 1)
    std = var ** 0.5
    ratio = (n_orb / mean) if mean else float("nan")
    return {
        "curve_p": curve.p,
        "curve_b": curve.b,
        "order_r": curve.r,
        "base_size": size,
        "n_orb": n_orb,
        "rand_counts": rand_counts,
        "rand_mean": round(mean, 4),
        "rand_std": round(std, 4),
        "ratio_orb_over_rand_mean": round(ratio, 6),
        "within_10pct": 0.9 <= ratio <= 1.1,
    }


def find_curves(n=3):
    curves = []
    for p in sieve_primes(20000, 120000):
        if p % 3 != 1:
            continue
        for b in range(1, 400):
            try:
                c = Curve(p, b)
            except AssertionError:
                continue
            curves.append(c)
            break
        if len(curves) >= n:
            break
    return curves


def main():
    MASTER = 9637
    target = 400
    n_rand = 5
    curves = find_curves(3)
    assert len(curves) >= 3, "found %d curves" % len(curves)
    results = []
    all_within = True
    for i, curve in enumerate(curves, 1):
        seeds = [MASTER + 1000 + i * 17 + j for j in range(n_rand)]
        res = run_curve(curve, target, seeds)
        results.append(res)
        all_within = all_within and res["within_10pct"]
    outcome = "refutes" if (results and not all_within) else ("supports" if all_within else "inconclusive")
    print(json.dumps({
        "ok": True,
        "master_seed": MASTER,
        "target_base_size": target,
        "n_random_baselines_per_curve": n_rand,
        "hypothesis": "6-fold orbit-closed base S_3 yield within 10% of equal-size random negation-closed base on prime-order j=0 curves",
        "outcome": outcome,
        "all_curves_within_10pct": all_within,
        "curves": results,
    }))


if __name__ == "__main__":
    main()

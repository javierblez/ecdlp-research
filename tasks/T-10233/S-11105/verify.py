#!/usr/bin/env python3
"""Mordell-lift height / collision census on certified prime-order j=0 curves.

For k in {16,20,24,28,32} build one pseudo-Mersenne prime p = 2^k - c
(c small, p = 1 mod 3) and one control prime of the same bit length far
from 2^k.  On each, find b so that E_b: y^2 = x^3 + b over F_p has prime
order r.  Candidate traces come from the Eisenstein-integer norm equation
a^2 + 3y^2 = 4p (the six sextic-twist traces are
+-a, +-(a+3y)/2, +-(a-3y)/2); certification does NOT rely on that list:
a non-identity point P with [r]P = O and r prime forces r | #E(F_p), and
the Hasse interval [p+1-2sqrt(p), p+1+2sqrt(p)] contains no other
multiple of r, so #E(F_p) = r exactly.

For seeded sampled points P = (X, Y), 0 <= X, Y < p, the canonical
Mordell lift parameter is B = Y^2 - X^3 (an exact integer, B = b mod p),
Delta(E_B) = -432 B^2.  Report log2|B|/log2(p) and
log2|Delta|/log2(p) statistics, exact B-collision counts among sampled
pairs, and collision counts over bounded representative shifts
(X + dx*p, Y + dy*p), dx, dy in {-2,-1,0,1,2}.

Deterministic (SplitMix64, fixed seeds).  Prints exactly one JSON object.
Integers above 2^53 would be encoded as strings; none occur in the output
(B values themselves are not printed, only ratios and counts).
"""
import json
import math
from collections import Counter

MASK64 = (1 << 64) - 1


class SplitMix64:
    def __init__(self, seed):
        self.state = seed & MASK64

    def next(self):
        self.state = (self.state + 0x9E3779B97F4A7C15) & MASK64
        z = self.state
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return z ^ (z >> 31)

    def below(self, n):
        return self.next() % n


def is_prime(n):
    """Deterministic Miller-Rabin for n < 2,152,302,898,747 (bases 2,7,61)."""
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 7, 61):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli(n, p):
    """sqrt(n) mod prime p, or None."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c, x, t, m = pow(z, q, p), pow(n, (q + 1) // 2, p), pow(n, q, p), s
    while t != 1:
        i, t2 = 1, t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        x, c, t, m = x * b % p, b * b % p, t * b * b % p, i
    return x


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 == 0:
            return None
        lam = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(n, P, p):
    R = None
    while n:
        if n & 1:
            R = ec_add(R, P, p)
        P = ec_add(P, P, p)
        n >>= 1
    return R


def trace_candidates(p):
    """Six sextic-twist traces from a^2 + 3y^2 = 4p (search y ascending)."""
    ymax = math.isqrt(4 * p // 3)
    for y in range(1, ymax + 1):
        a2 = 4 * p - 3 * y * y
        a = math.isqrt(a2)
        if a * a == a2 and a > 0:
            return sorted({a, -a, (a + 3 * y) // 2, -(a + 3 * y) // 2,
                           (a - 3 * y) // 2, -(a - 3 * y) // 2}), a, y
    raise AssertionError("no norm representation for p=%d" % p)


def first_points(p, b, count=2):
    pts, x = [], 0
    while len(pts) < count:
        rhs = (x * x * x + b) % p
        y = tonelli(rhs, p)
        if y is not None and y != 0:
            pts.append((x, y))
        x += 1
        assert x < 10000, "no point found"
    return pts


def find_curve(p):
    """Return (b, r, trace, G, omega, lam) with #E_b(F_p) = r prime, or None."""
    traces, a, y = trace_candidates(p)
    prime_rs = [(p + 1 - t, t) for t in traces
                if is_prime(p + 1 - t) and (p + 1 - t) % 3 == 1]
    if not prime_rs:
        return None
    for b in range(1, 2000):
        pts = first_points(p, b, 2)
        for r, t in prime_rs:
            if ec_mul(r, pts[0], p) is not None:
                continue
            if ec_mul(r, pts[1], p) is not None:
                continue
            # Certified: r prime, r | #E, Hasse interval has no 2nd multiple.
            assert (r - (p + 1)) ** 2 <= 4 * p
            assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2
            omega = None
            for h in range(2, 100):
                w = pow(h, (p - 1) // 3, p)
                if w != 1:
                    omega = w
                    break
            assert omega is not None and pow(omega, 3, p) == 1
            G = pts[0]
            phiG = (omega * G[0] % p, G[1])
            s = tonelli(-3, r)
            assert s is not None
            lam = None
            for cand in ((-1 + s) * pow(2, -1, r) % r,
                         (-1 - s) * pow(2, -1, r) % r):
                if (cand * cand + cand + 1) % r == 0 and ec_mul(cand, G, p) == phiG:
                    lam = cand
                    break
            assert lam is not None, "phi is not a scalar on G"
            return b, r, t, G, omega, lam, a, y
    return None


def find_pseudo(k):
    c = 3
    while c < 10 ** 6:
        p = (1 << k) - c
        if p % 3 == 1 and is_prime(p):
            got = find_curve(p)
            if got:
                return p, c, got
        c += 6
    raise AssertionError("no pseudo-Mersenne curve for k=%d" % k)


def find_control(k):
    rng = SplitMix64(0xC0FFEE + k)
    lo, hi = 1 << (k - 1), (1 << k) - (1 << (k - 2))  # far below 2^k
    while True:
        p = lo + rng.below(hi - lo)
        p |= 1
        if p % 3 == 1 and is_prime(p):
            got = find_curve(p)
            if got:
                return p, (1 << k) - p, got


def stats(vals):
    v = sorted(vals)
    n = len(v)
    med = v[n // 2] if n % 2 else (v[n // 2 - 1] + v[n // 2]) / 2
    return {"mean": round(sum(v) / n, 6), "median": round(med, 6),
            "min": round(v[0], 6), "max": round(v[-1], 6)}


def census(kind, k, p, dist, got, sample_n=192):
    b, r, t, G, omega, lam, a, y = got
    assert is_prime(p) and is_prime(r) and p % 3 == 1
    assert ec_mul(r, G, p) is None and G is not None
    assert ec_mul(lam, G, p) == (omega * G[0] % p, G[1])
    rng = SplitMix64(0x5EED0000 + 1000 * k + (0 if kind == "pseudo" else 1))
    logp = math.log2(p)
    heights, discs, bvals, pts = [], [], [], []
    neg = 0
    used = set()
    while len(pts) < sample_n:
        s = 1 + rng.below(r - 1)
        # No repeated point and no antipodal pair: P vs -P share a shifted
        # B value trivially (dy = -1), which would fake a collision.
        if s in used or (r - s) in used:
            continue
        used.add(s)
        P = ec_mul(s, G, p)
        assert P is not None and ec_mul(r, P, p) is None
        X, Y = P
        assert (Y * Y - X * X * X - b) % p == 0
        B = Y * Y - X * X * X
        assert B % p == b % p and B != 0
        if B < 0:
            neg += 1
        heights.append(math.log2(abs(B)) / logp)
        discs.append((math.log2(432) + 2 * math.log2(abs(B))) / logp)
        bvals.append(B)
        pts.append(P)
    canon = sum(v * (v - 1) // 2 for v in Counter(bvals).values())
    seen, shifted_pairs = {}, set()
    for idx, (X, Y) in enumerate(pts):
        for dx in (-2, -1, 0, 1, 2):
            for dy in (-2, -1, 0, 1, 2):
                v = (Y + dy * p) ** 2 - (X + dx * p) ** 3
                j = seen.setdefault(v, idx)
                if j != idx:
                    shifted_pairs.add((j, idx))
    return {
        "kind": kind, "k": k, "p": p, "distance_to_2k": dist,
        "b": b, "r": r, "trace": t, "norm_a": a, "norm_y": y,
        "omega": omega, "lambda": lam, "generator": [G[0], G[1]],
        "sample_n": sample_n, "pairs": sample_n * (sample_n - 1) // 2,
        "negative_B_fraction": round(neg / sample_n, 6),
        "log2_absB_over_log2p": stats(heights),
        "log2_absDelta_over_log2p": stats(discs),
        "canonical_B_collision_pairs": canon,
        "shifted_collision_pairs_dxdy_in_-2_2": len(shifted_pairs),
        "checks": {"p_prime": True, "r_prime": True, "p_mod3_eq1": True,
                   "rG_is_O": True, "phiG_eq_lambdaG": True,
                   "all_sampled_rP_is_O": True, "B_mod_p_eq_b": True},
    }


def main():
    curves, comparison = [], []
    for k in (16, 20, 24, 28, 32):
        p, c, got = find_pseudo(k)
        pseudo = census("pseudo", k, p, c, got)
        p2, d2, got2 = find_control(k)
        control = census("control", k, p2, d2, got2)
        curves += [pseudo, control]
        comparison.append({
            "k": k,
            "pseudo_c": c,
            "mean_height_diff_pseudo_minus_control": round(
                pseudo["log2_absB_over_log2p"]["mean"]
                - control["log2_absB_over_log2p"]["mean"], 6),
            "median_height_diff_pseudo_minus_control": round(
                pseudo["log2_absB_over_log2p"]["median"]
                - control["log2_absB_over_log2p"]["median"], 6),
        })
    out = {"task": "T-10233", "seed_base": "0x5EED0000",
           "curves": curves, "comparison": comparison,
           "all_checks_pass": True}
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

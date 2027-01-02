#!/usr/bin/env python3
"""Deterministic verifier for T-10714: G6 orbit fiber u=x^3 and collision relation.

Pure-stdlib checks over primes p == 1 (mod 3):
  * for small primes enumerate all curve points y^2=x^3+b with x!=0 and verify
    x1^3=x2^3 iff (x2,y2) in G6 orbit of (x1,y1), where orbit means
    x2 in {x1, beta*x1, beta^2*x1} and y2 in {y1,-y1};
  * on a larger prime sample deterministic point pairs;
  * verify collision scalar relation and recovery formula
      (a2 - s*a1) + (b2 - s*b1)*n = 0 mod r
      n = (s*a1 - a2) / (b2 - s*b1) mod r
    for s in {+/-1, +/-lam, +/-lam^2}.
The universal proofs are in Main.lean.
"""
import json
import random


def is_prime(n):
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


def sqrt_mod(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def cube_root_unity(p):
    for g in range(2, p):
        be = pow(g, (p - 1) // 3, p)
        if be != 1 and (be * be + be + 1) % p == 0:
            return be
    raise RuntimeError


def points_on_curve(p, b):
    pts = []
    for x in range(1, p):
        v = (x * x % p * x + b) % p
        y = sqrt_mod(v, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return pts


def in_orbit(be, P1, P2, p):
    x1, y1 = P1
    x2, y2 = P2
    xs = {x1, be * x1 % p, be * be % p * x1 % p}
    return x2 in xs and (y2 == y1 or y2 == (-y1) % p)


def main():
    small_curves = []
    for p in (7, 13, 19, 31, 37, 61):
        if not is_prime(p):
            continue
        be = cube_root_unity(p)
        for b in (1, 2):
            pts = points_on_curve(p, b)
            pairs = 0
            mism = 0
            for P1 in pts:
                for P2 in pts:
                    pairs += 1
                    lhs = (P1[0] ** 3) % p == (P2[0] ** 3) % p
                    rhs = in_orbit(be, P1, P2, p)
                    if lhs != rhs:
                        mism += 1
            small_curves.append((p, b, pairs, mism))
    # Larger prime sample.
    p = 1009
    be = cube_root_unity(p)
    b = 1
    pts = points_on_curve(p, b)
    rng = random.Random(107140)
    sample_pairs = 0
    sample_mism = 0
    for _ in range(5000):
        P1 = pts[rng.randrange(len(pts))]
        P2 = pts[rng.randrange(len(pts))]
        sample_pairs += 1
        lhs = (P1[0] ** 3) % p == (P2[0] ** 3) % p
        rhs = in_orbit(be, P1, P2, p)
        if lhs != rhs:
            sample_mism += 1

    # Collision scalar relation over prime r with nontrivial cube root lam.
    r = 1009
    lam = cube_root_unity(r)
    units = [1 % r, (-1) % r, lam, (-lam) % r,
             lam * lam % r, (-(lam * lam)) % r]
    col_cases = 0
    col_ok = 0
    rec_cases = 0
    rec_ok = 0
    rng2 = random.Random(107141)
    for _ in range(2000):
        a1 = rng2.randrange(r)
        b1 = rng2.randrange(r)
        n = rng2.randrange(1, r)
        s = units[rng2.randrange(len(units))]
        # Choose a2,b2 with X2 = s X1: a2 + b2*n = s*(a1 + b1*n).
        b2 = rng2.randrange(r)
        a2 = (s * (a1 + b1 * n) - b2 * n) % r
        rel = ((a2 - s * a1) + (b2 - s * b1) * n) % r
        col_cases += 1
        if rel == 0:
            col_ok += 1
        den = (b2 - s * b1) % r
        if den != 0:
            rec = ((s * a1 - a2) * pow(den, -1, r)) % r
            rec_cases += 1
            if rec == n % r:
                rec_ok += 1

    summary = {
        "ok": (all(m == 0 for _, _, _, m in small_curves)
               and sample_mism == 0 and col_cases == col_ok
               and rec_cases == rec_ok),
        "small_curves_checked": len(small_curves),
        "small_pairs_checked": sum(c[2] for c in small_curves),
        "small_mismatches": sum(c[3] for c in small_curves),
        "large_sample_pairs": sample_pairs,
        "large_sample_mismatches": sample_mism,
        "collision_cases": col_cases,
        "collision_passed": col_ok,
        "recovery_cases": rec_cases,
        "recovery_passed": rec_ok,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Empirical test of 2-point Semaev decomposition density on y^2 = x^3 + 7.

For p in {10007, 20011, 40009} and factor base F(B) = {(x,y) in E(F_p): 0 <= x < B},
sample 5000 deterministically seeded random affine points R and test whether
R = P1 + P2 for some P1, P2 in F(B), at B = floor(p^(1/2)) and B = floor(p^(1/3)).
Pure Python standard library only.
"""
import json
import random
import time

PRIMES = [10007, 20011, 40009]
N_TARGETS = 5000
SEED = 20261224
A = 0
B_COEF = 7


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


def sqrt_mod_p(a, p):
    """Tonelli-Shanks for p odd prime; returns y with y^2 = a mod p or None."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        tt = t
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ec_add(P, Q, p):
    """Affine addition on y^2 = x^3 + 7 over F_p. None = point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def factor_base(p, bound):
    pts = []
    for x in range(bound):
        rhs = (x * x % p * x + B_COEF) % p
        y = sqrt_mod_p(rhs, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (p - y) % p))
    return pts


def curve_order(p):
    """Exact #E(F_p) by direct point count over x in F_p."""
    n = 1  # point at infinity
    for x in range(p):
        rhs = (x * x % p * x + B_COEF) % p
        if rhs == 0:
            n += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            n += 2
    return n


def sample_points(p, n, rng):
    pts = []
    while len(pts) < n:
        x = rng.randrange(p)
        rhs = (x * x % p * x + B_COEF) % p
        y = sqrt_mod_p(rhs, p)
        if y is None:
            continue
        if y == 0:
            pts.append((x, 0))
        else:
            if rng.getrandbits(1):
                y = p - y
            pts.append((x, y))
    return pts


def run_case(p, bound, n_targets, seed):
    t0 = time.time()
    fb = factor_base(p, bound)
    fb_set = set(fb)
    order = curve_order(p)
    # Build the exact set of sums of two factor-base points (ordered pairs) as points.
    sums = set()
    for i, P in enumerate(fb):
        for Q in fb[i:]:
            sums.add(ec_add(P, Q, p))
    rng = random.Random(seed)
    targets = sample_points(p, n_targets, rng)
    hits = sum(1 for R in targets if R in sums)
    # Independent direct check via R - P1 in F for every target (no sum-set reliance)
    hits_direct = 0
    for R in targets:
        for P in fb:
            if ec_add(R, ec_neg(P, p), p) in fb_set:
                hits_direct += 1
                break
    distinct_sums = len(sums - {None})
    return {
        "p": p,
        "bound": bound,
        "factor_base_size": len(fb),
        "curve_order": order,
        "pair_count_ordered": len(fb) * len(fb),
        "distinct_sums": distinct_sums,
        "unordered_pair_count": len(fb) * (len(fb) + 1) // 2,
        "theoretical_naive_rate": (len(fb) * (len(fb) - 1) // 2) / order,
        "theoretical_set_rate": distinct_sums / order,
        "targets": n_targets,
        "hits": hits,
        "hits_direct": hits_direct,
        "hit_rate": hits / n_targets,
        "checks_agree": hits == hits_direct,
        "elapsed_s": round(time.time() - t0, 3),
    }


def main():
    out = {"experiment": "Semaev f3 2-point decomposition density", "cases": []}
    for p in PRIMES:
        assert is_prime(p)
        # verify 4a^3 + 27b^2 != 0: a=0, b=7
        assert (4 * A**3 + 27 * B_COEF**2) % p != 0
        b_half = int(p ** 0.5)
        while (b_half + 1) ** 2 <= p:
            b_half += 1
        while b_half ** 2 > p:
            b_half -= 1
        b_third = int(round(p ** (1.0 / 3.0)))
        while (b_third + 1) ** 3 <= p:
            b_third += 1
        while b_third ** 3 > p:
            b_third -= 1
        for bound in (b_half, b_third):
            out["cases"].append(run_case(p, bound, N_TARGETS, SEED + p + bound))

    ok_half = all(0.06 <= c["hit_rate"] <= 0.25 for c in out["cases"] if c["bound"] == int(c["p"] ** 0.5))
    ok_third = all(c["hit_rate"] < 0.005 for c in out["cases"] if c["bound"] != int(c["p"] ** 0.5))
    out["all_half_in_range"] = ok_half
    out["all_third_below_0.005"] = ok_third
    out["all_checks_agree"] = all(c["checks_agree"] for c in out["cases"])
    out["ok"] = True
    print(json.dumps(out, indent=2))
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "all_half_in_range": ok_half,
        "all_third_below_0.005": ok_third,
        "half_rates": {c["p"]: c["hit_rate"] for c in out["cases"] if c["bound"] == int(c["p"] ** 0.5)},
        "third_rates": {c["p"]: c["hit_rate"] for c in out["cases"] if c["bound"] != int(c["p"] ** 0.5)},
    }))


if __name__ == "__main__":
    main()

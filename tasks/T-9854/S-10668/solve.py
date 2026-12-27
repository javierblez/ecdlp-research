#!/usr/bin/env python3
"""T-9854: phi-closed CM-orbit factor bases vs random factor bases.

For prime-order j=0 curves E_b: y^2 = x^3 + b over F_p (p == 1 mod 3), test
whether a factor base closed under the order-3 automorphism
phi(x,y) = (beta*x, y) produces more non-trivial 3-term relations
P1 + P2 + P3 = O (three distinct phi-orbits) than a uniform random
negation-symmetric factor base of the same size.

Protocol: 30 seeded trials per curve, B = 3*floor(r^(1/3)), exact Python
arithmetic, no floating point in the arithmetic.  Pure stdlib, deterministic.
"""

import json
import math
import random
import statistics
import sys

CURVES = [
    # name, p, b, r (claimed prime order), beta (primitive cube root)
    ("E1", 4003, 2, 4111, 822),
    ("E2", 8011, 14, 8191, 7921),
    ("E3", 12043, 5, 11827, 8879),
    ("E4", 16069, 2, 15823, 14117),
]
TRIALS = 30
BASE_SEED = 2026


def inv(a, p):
    return pow(a % p, p - 2, p)


def add(P, Q, p):
    """Affine addition on y^2 = x^3 + b (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        # doubling
        lam = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv((x2 - x1) % p, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def sqrt_mod(a, p):
    """Modular square root (Tonelli-Shanks), or None if non-residue."""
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
        s += 1
        q //= 2
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def curve_order(p, b):
    """Exact #E via Legendre sum (p is small here)."""
    total = 0
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            continue
        total += 1 if pow(rhs, (p - 1) // 2, p) == 1 else -1
    return p + 1 + total


def build_curve(p, b, r, beta):
    if (beta * beta + beta + 1) % p != 0:
        raise ValueError("beta is not a primitive cube root of unity")
    if beta % p == 1:
        raise ValueError("beta == 1")
    n = curve_order(p, b)
    if n != r:
        raise ValueError(f"order mismatch: computed {n}, claimed {r}")

    valid_x = []
    pts = {}
    for x in range(1, p):  # exclude x = 0
        rhs = (x * x % p * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        valid_x.append(x)
        pts[x] = (x, y)
    if len(valid_x) * 2 != r - 1:
        # r is odd, so (r-1)/2 non-infinity x-values should exist.
        raise ValueError(f"valid x count mismatch: {len(valid_x)*2} != {r-1}")

    # canonical phi-orbits among valid x (x != 0); each orbit has size 3.
    rep_to_orbit = {}
    for x in valid_x:
        ox = (beta * x) % p
        ox2 = (beta * ox) % p
        rep = min(x, ox, ox2)
        rep_to_orbit.setdefault(rep, (x, ox, ox2))
    orbits = list(rep_to_orbit.values())
    if any(len(set(o)) != 3 for o in orbits):
        raise ValueError("non-free phi orbit")
    if len(orbits) * 3 != len(valid_x):
        raise ValueError("orbits do not partition valid x")

    return {
        "name": None, "p": p, "b": b, "r": r, "beta": beta,
        "order": n, "valid_x": valid_x, "pts": pts,
        "orbits": orbits,
    }


def sample_cm_base(rng, curves_data, m):
    chosen = rng.sample(range(len(curves_data["orbits"])), m)
    X = []
    for idx in chosen:
        X.extend(curves_data["orbits"][idx])
    assert len(X) == 3 * m and len(set(X)) == 3 * m
    return X


def sample_random_base(rng, valid_x, B):
    return rng.sample(valid_x, B)


def count_relations(X, pts, p):
    """Count unordered triples of distinct x-coordinates admitting lifts with
    P1 + P2 + P3 = O.  Each triple is counted exactly once (i<j<k)."""
    n = len(X)
    count = 0
    for i in range(n - 2):
        Pi = pts[X[i]]
        xi = X[i]
        for j in range(i + 1, n - 1):
            Pj = pts[X[j]]
            s1 = add(Pi, Pj, p)
            s2 = add(Pi, neg(Pj, p), p)
            vals = {s1[0], s2[0]}
            # If the sum is O, its x-coordinate is undefined; then no distinct
            # third x can make a 3-term relation (the pair alone is O).
            for k in range(j + 1, n):
                if X[k] in vals:
                    count += 1
    return count


def count_full_orbits(Xset, orbits):
    return sum(1 for o in orbits if all(x in Xset for x in o))


def welch_t(a, b):
    na, nb = len(a), len(b)
    ma, mb = statistics.mean(a), statistics.mean(b)
    va, vb = statistics.variance(a), statistics.variance(b)
    se = math.sqrt(va / na + vb / nb)
    if se == 0:
        return 0.0 if ma == mb else math.inf
    return (ma - mb) / se


def main():
    results = []
    for ci, (name, p, b, r, beta) in enumerate(CURVES):
        data = build_curve(p, b, r, beta)
        data["name"] = name
        m = int(round(r ** (1.0 / 3.0)))
        # exact floor of integer cube root
        m = 0
        while (m + 1) ** 3 <= r:
            m += 1
        B = 3 * m
        if B > len(data["valid_x"]):
            raise ValueError("factor base larger than valid x-set")

        rng = random.Random(BASE_SEED + ci)
        n_cm_list = []
        n_rand_list = []
        for _ in range(TRIALS):
            Xcm = sample_cm_base(rng, data, m)
            Xrand = sample_random_base(rng, data["valid_x"], B)

            Ncm_total = count_relations(Xcm, data["pts"], p)
            Nrand_total = count_relations(Xrand, data["pts"], p)

            trivial_cm = m  # exactly the m sampled CM orbits are in Xcm
            trivial_rand = count_full_orbits(set(Xrand), data["orbits"])

            n_cm_list.append(Ncm_total - trivial_cm)
            n_rand_list.append(Nrand_total - trivial_rand)

        mean_cm = statistics.mean(n_cm_list)
        mean_rand = statistics.mean(n_rand_list)
        ratio = mean_cm / mean_rand if mean_rand else math.inf
        t = welch_t(n_cm_list, n_rand_list)
        results.append({
            "curve": name,
            "p": p,
            "b": b,
            "r": r,
            "beta": beta,
            "verified_order": data["order"] == r,
            "beta_cube_root": (beta * beta + beta + 1) % p == 0,
            "m_orbits": m,
            "B": B,
            "trials": TRIALS,
            "mean_N_cm": mean_cm,
            "std_N_cm": statistics.pstdev(n_cm_list),
            "mean_N_rand": mean_rand,
            "std_N_rand": statistics.pstdev(n_rand_list),
            "ratio_mean_cm_over_rand": ratio,
            "welch_t": t,
        "all_ratios_within_0.85_1.15": None,
        })

    all_within = all(0.85 <= r["ratio_mean_cm_over_rand"] <= 1.15 for r in results)
    for r in results:
        r["all_ratios_within_0.85_1.15"] = all_within
    max_abs_t = max(abs(r["welch_t"]) for r in results)
    verdict = "confirmed" if all_within else "refuted"

    out = {
        "task": "T-9854",
        "curves": results,
        "trials_per_curve": TRIALS,
        "B_rule": "3*floor(r^(1/3))",
        "all_ratios_within_0.85_1.15": all_within,
        "max_abs_welch_t": max_abs_t,
        "verdict": verdict,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))
    try:
        import os
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "result.json")
        with open(out_path, "w") as f:
            json.dump(out, f, indent=2, sort_keys=True)
    except OSError:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main())
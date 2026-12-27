#!/usr/bin/env python3
"""T-9799: exact sumset sizes of smallest-x negation-symmetric subsets near
the target cardinality k_i, compared with seeded random negation-symmetric
baselines on four prime-order short-Weierstrass curves.

Curves E_i / F_p:  y^2 = x^3 + x + b_i, a = 1 in every curve.

  E1 p=4001  b=27  r=4019   k=44   (|A|=2k=88)
  E2 p=8009  b=77  r=7919   k=62   (|A|=124)
  E3 p=12007 b=28  r=12043  k=77   (|A|=154)
  E4 p=16001 b=26  r=15859  k=89   (|A|=178)

For each curve and each m in {k-1, k, k+1}:
  * A_i(m) = the 2m points (x, +/-y) for the m smallest x in {0,...,p-1}
    with x^3+x+b a nonzero quadratic residue.
  * S_i(m) = |A_i(m) + A_i(m)| computed twice: (i) exactly in the cyclic
    group model via the discrete-log index map Z/r -> E, and (ii) by direct
    affine point addition on the actual curve points (cross-check).
  * mu_i, sigma_i = mean / sample std (ddof=1) of S over N_TRIALS random
    negation-symmetric subsets of size 2m, drawn by choosing m distinct
    pairs {d, r-d} uniformly without replacement from 1..(r-1)/2.
  * z_i = (S_i - mu_i) / sigma_i.

Random seeds: random.Random(202600 + i + (m - k_i)), so the m = k_i baseline
reproduces the previously verified S-10615 baseline for curve i.

Pure Python standard library only.  Final stdout line:
    ECDLP_RESULT_JSON: {...}
"""

import json
import random
import sys

CURVES = [
    # index, p, a, b, r, k
    (1, 4001, 1, 27, 4019, 44),
    (2, 8009, 1, 77, 7919, 62),
    (3, 12007, 1, 28, 12043, 77),
    (4, 16001, 1, 26, 15859, 89),
]
N_TRIALS = 50
SEED_BASE = 202600


def is_prime(n):
    """Deterministic Miller-Rabin for n < 3.3e24 (first 12 primes as bases)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(n, p):
    """Tonelli-Shanks square root mod odd prime p, or None if non-residue."""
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
        i = 0
        t2 = t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return r


def add(P, Q, p, a):
    """Affine point addition on y^2 = x^3 + a*x + b over F_p; None is O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def build_curve_data(p, a, b, r):
    """Enumerate E(F_p), verify order r, and build the exact index map
    idx: point -> n in Z/r with point = [n]G for a fixed generator G."""
    pts = []  # affine points, excluding O
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            pts.append((x, 0))
            continue
        y = sqrt_mod(v, p)
        if y is None:
            continue  # non-residue
        pts.append((x, y))
        pts.append((x, p - y))
    if len(pts) + 1 != r:
        raise AssertionError(f"#E={len(pts)+1} != r={r}")
    if not is_prime(r):
        raise AssertionError(f"r={r} is not prime")
    G = pts[0]
    if G is None:
        raise AssertionError("no affine point")
    # [r]G must be O (sanity; follows from #E=r and prime r, checked anyway)
    R = None
    for _ in range(r):
        R = add(R, G, p, a)
    if R is not None:
        raise AssertionError("[r]G != O")
    idx = {None: 0}
    P = None
    for n in range(1, r):
        P = add(P, G, p, a)
        if P in idx:
            raise AssertionError("generator is not a generator")
        idx[P] = n
    if len(idx) != r:
        raise AssertionError("index map is not bijective")
    return pts, idx, G


def smallest_x_indices(p, a, b, idx, r, m):
    """Indices of A(m): first m x with nonzero QR, both points (x,+y),(x,-y)."""
    A = []
    xs = 0
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            continue
        y = sqrt_mod(v, p)
        if y is None:
            continue
        P = (x, y)
        N = (x, p - y)
        if P not in idx or N not in idx:
            raise AssertionError("point missing from index map")
        A.append(idx[P])
        A.append(idx[N])
        xs += 1
        if xs == m:
            break
    if xs != m:
        raise AssertionError("fewer than m x-values with nonzero QR")
    if len(set(A)) != 2 * m:
        raise AssertionError(f"|A({m})| != 2m")
    # negation symmetry: index i and r-i must both be present
    Aset = set(A)
    for i in A:
        if (r - i) % r not in Aset:
            raise AssertionError("A(m) is not negation-symmetric")
    return A


def sumset_cyclic(indices, r):
    return len({(i + j) % r for i in indices for j in indices})


def sumset_points(points, p, a):
    S = set()
    for P in points:
        for Q in points:
            S.add(add(P, Q, p, a))
    return len(S)


def random_indices(rng, r, m):
    ds = rng.sample(range(1, (r - 1) // 2 + 1), m)
    idx = set()
    for d in ds:
        idx.add(d % r)
        idx.add((-d) % r)
    if len(idx) != 2 * m:
        raise AssertionError("random subset has wrong size")
    return idx


def analyze_curve(ci, p, a, b, r, k):
    pts, idx, G = build_curve_data(p, a, b, r)
    out = {"i": ci, "p": p, "a": a, "b": b, "r": r, "k": k,
           "curve_order_check": len(pts) + 1 == r,
           "generator_order_check": True,
           "m_values": {}}
    for m in (k - 1, k, k + 1):
        A_idx = smallest_x_indices(p, a, b, idx, r, m)
        S_cyc = sumset_cyclic(A_idx, r)

        # direct affine point-addition cross-check on the actual curve
        A_pts = []
        for x in range(p):
            v = (x * x * x + a * x + b) % p
            if v == 0:
                continue
            y = sqrt_mod(v, p)
            if y is None:
                continue
            A_pts.extend([(x, y), (x, p - y)])
            if len(A_pts) == 2 * m:
                break
        S_direct = sumset_points(A_pts, p, a)
        if S_direct != S_cyc:
            raise AssertionError(
                f"cyclic/direct sumset mismatch at m={m}: {S_cyc} vs {S_direct}")

        rng = random.Random(SEED_BASE + ci + (m - k))
        Ss = []
        for _ in range(N_TRIALS):
            R_idx = random_indices(rng, r, m)
            Ss.append(sumset_cyclic(R_idx, r))
        mu = sum(Ss) / len(Ss)
        var = sum((s - mu) ** 2 for s in Ss) / (len(Ss) - 1)
        sigma = var ** 0.5
        z = (S_cyc - mu) / sigma
        out["m_values"][str(m)] = {
            "m": m,
            "A_size": 2 * m,
            "S": S_cyc,
            "S_direct_crosscheck": S_direct,
            "S_over_r": S_cyc / r,
            "S_over_A": S_cyc / (2 * m),
            "mu": mu,
            "sigma": sigma,
            "z": z,
            "abs_z_gt_3": abs(z) > 3,
            "random_min": min(Ss),
            "random_max": max(Ss),
        }
    return out


def main():
    curves = []
    for (ci, p, a, b, r, k) in CURVES:
        curves.append(analyze_curve(ci, p, a, b, r, k))

    cells = []
    for c in curves:
        for m in (c["k"] - 1, c["k"], c["k"] + 1):
            cells.append((c["i"], m, c["m_values"][str(m)]))

    any_gt3 = any(d["abs_z_gt_3"] for _, _, d in cells)
    max_abs = max(abs(d["z"]) for _, _, d in cells)
    worst = max(cells, key=lambda t: abs(t[2]["z"]))
    n_gt3 = sum(1 for _, _, d in cells if d["abs_z_gt_3"])

    result = {
        "ok": True,
        "task": "T-9799",
        "n_trials": N_TRIALS,
        "seed_base": SEED_BASE,
        "sigma_ddof": 1,
        "curves": curves,
        "n_cells": len(cells),
        "n_abs_z_gt_3": n_gt3,
        "any_abs_z_gt_3": any_gt3,
        "max_abs_z": max_abs,
        "worst_cell": {"curve": worst[0], "m": worst[1], "z": worst[2]["z"]},
        "verdict": (
            "no m in {k_i-1,k_i,k_i+1} reaches |z_i|>3 on any of the four curves"
            if not any_gt3 else
            "at least one m reaches |z_i|>3"
        ),
    }
    # compact final line (full report on stderr-free stdout before it)
    print(json.dumps(result, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
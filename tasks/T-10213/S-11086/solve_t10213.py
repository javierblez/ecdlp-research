#!/usr/bin/env python3
"""
T-10213: Spectral expansion of small-x Cayley graphs on prime-order E(F_p).

Pure-stdlib deterministic experiment. For the first 8 primes p >= 1009 that
admit a smallest b >= 1 with E_{p,b}: y^2 = x^3 + x + b nonsingular
(4 + 27 b^2 != 0 mod p) and prime group order r = #E(F_p) != p:

  * fix generator P = (smallest x, smallest y) != O
  * for each k in {8, 16, 32}: S_x(k) = {+-Q_1,...,+-Q_k}, the k negation
    pairs with smallest affine x-coordinates; a_j = log_P(Q_j)
  * lambda(S) = max_{1<=m<=(r-1)/2} |(1/k) sum_j cos(2 pi m a_j / r)|
  * verify the exact Parseval lower bound
    lambda(S) >= sqrt((r - 2k) / (2 k (r - 1)))
  * M = 50 seeded random symmetric controls per cell; report mu, sigma,
    per-cell z-scores, fraction |z| <= 2.5, pooled mean z.

Runs in < 90s. Prints a JSON result line ending with {"ok": true}.
"""
import math
import json
import random
import time

SEED = 10213
M = 50
KS = (8, 16, 32)
P_MIN = 1009
NUM_CURVES = 8
Z_THRESH = 2.5


# ----------------------------------------------------------------------
# Helpers
# ----------------------------------------------------------------------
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


def next_prime_at_least(n):
    if n <= 2:
        return 2
    p = n if n % 2 else n + 1
    while not is_prime(p):
        p += 2
    return p


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * x1 * x1 + 1) % p       # a = 1
        den = pow(2 * y1, p - 2, p)
    else:
        num = (y2 - y1) % p
        den = pow((x2 - x1) % p, p - 2, p)
    lam = (num * den) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


# ----------------------------------------------------------------------
# Curve selection
# ----------------------------------------------------------------------
def find_curves():
    curves = []
    p = P_MIN
    while len(curves) < NUM_CURVES:
        p = next_prime_at_least(p)
        found = None
        b = 1
        while b <= 2000:  # generous cap; statistically found far earlier
            if (4 + 27 * b * b) % p == 0:
                b += 1
                continue
            r, pts = curve_data(b, p)
            if is_prime(r) and r != p:
                found = (p, b, r, pts)
                break
            b += 1
        if found is None:
            # no valid b in range; skip this prime
            p += 1
            continue
        curves.append((found[0], found[1]))  # (p, b)
        p += 1  # move to next prime candidate
    return curves


def curve_data(b, p):
    # roots[v] = list of y with y^2 = v mod p (in increasing y)
    roots = [[] for _ in range(p)]
    for y in range(p):
        roots[(y * y) % p].append(y)
    pts_by_x = []
    total = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        ys = roots[rhs]
        if ys:
            total += len(ys)
            pts_by_x.append((x, ys))
    return total, (roots, pts_by_x)


def build_curve(b, p):
    r, (roots, pts_by_x) = curve_data(b, p)
    assert is_prime(r) and r != p
    # generator P: smallest x, then smallest y
    P = None
    for x, ys in pts_by_x:
        P = (x, ys[0])
        break
    assert P is not None
    # discrete log table: point -> log_P(point), by iterative addition
    logtab = {}
    Q = P
    for j in range(1, r):
        logtab[Q] = j
        Q = ec_add(Q, P, p)
    assert Q is None, "log table did not close at O"  # r*P = O
    # canonical representative c(a) = min(a, r-a) in 1..(r-1)/2
    half = (r - 1) // 2
    # cosine table cos(2 pi m c / r), m in 0..half, c in 0..half
    cos_table = [[0.0] * (half + 1) for _ in range(half + 1)]
    for m in range(half + 1):
        for c in range(half + 1):
            cos_table[m][c] = math.cos(2.0 * math.pi * m * c / r)
    return {
        "p": p, "b": b, "r": r, "P": P, "logtab": logtab,
        "roots": roots, "pts_by_x": pts_by_x, "half": half,
        "cos_table": cos_table,
    }


def canon(a, r):
    return a if a <= r - a else r - a


def lambda_of(curve, cs, k):
    """cs = list of canonical reps c_j = min(a_j, r-a_j)."""
    r = curve["r"]
    half = curve["half"]
    ct = curve["cos_table"]
    best = 0.0
    for m in range(1, half + 1):
        row = ct[m]
        s = 0.0
        for c in cs:
            s += row[c]
        v = abs(s)
        if v > best:
            best = v
    return best / k


def small_x_logs(curve, k):
    """k smallest-x negation pairs -> canonical reps of logs."""
    r = curve["r"]
    half = curve["half"]
    logtab = curve["logtab"]
    pts_by_x = curve["pts_by_x"]
    assert len(pts_by_x) >= half, (len(pts_by_x), half)
    cs = []
    for x, ys in pts_by_x[:k]:
        Q = (x, ys[0])                 # representative, smallest y for that x
        a = logtab[Q]
        cs.append(canon(a, r))
    assert len(set(cs)) == k, "duplicate negation pairs"
    return cs


def parseval_bound(r, k):
    return math.sqrt((r - 2 * k) / (2.0 * k * (r - 1)))


def main():
    t0 = time.time()
    curves = find_curves()
    assert len(curves) == NUM_CURVES

    cells = []
    all_z = []
    parseval_ok = 0
    total_cells = 0

    curve_dicts = []
    for (p, b) in curves:
        curve = build_curve(b, p)
        curve_dicts.append(curve)
        p, b, r = curve["p"], curve["b"], curve["r"]
        for k in KS:
            total_cells += 1
            cs = small_x_logs(curve, k)
            lam_x = lambda_of(curve, cs, k)
            bound = parseval_bound(r, k)
            pv_ok = lam_x >= bound - 1e-12
            parseval_ok += 1 if pv_ok else 0

            # M = 50 seeded random symmetric controls
            half = curve["half"]
            rng = random.Random(p * 1000 + k)
            rand_lams = []
            for _ in range(M):
                rcs = rng.sample(range(1, half + 1), k)
                rand_lams.append(lambda_of(curve, rcs, k))
            mu = sum(rand_lams) / M
            var = sum((v - mu) ** 2 for v in rand_lams) / M   # ddof=0
            sigma = math.sqrt(var)
            z = (lam_x - mu) / sigma if sigma > 0 else 0.0
            all_z.append(z)

            cells.append({
                "p": p, "b": b, "r": r, "k": k,
                "lambda": lam_x, "parseval_bound": bound,
                "parseval_ok": bool(pv_ok),
                "mu_rand": mu, "sigma_rand": sigma,
                "z": z, "abs_z": abs(z),
                "within": abs(z) <= Z_THRESH,
            })
            print(f"p={p} b={b} r={r} k={k} lambda={lam_x:.6f} "
                  f"bound={bound:.6f} PV={'OK' if pv_ok else 'FAIL'} "
                  f"mu={mu:.6f} sigma={sigma:.6f} z={z:+.4f} |z|={abs(z):.4f}")

    within = sum(1 for c in cells if c["within"])
    pooled_mean = sum(all_z) / len(all_z)
    elapsed = time.time() - t0

    supports = (parseval_ok == total_cells and within >= 22
                and -0.5 <= pooled_mean <= 0.5)
    result = {
        "ok": True,
        "task": "T-10213",
        "num_curves": len(curves),
        "curves": [{"p": c["p"], "b": c["b"], "r": c["r"], "P": c["P"]} for c in curve_dicts],
        "total_cells": total_cells,
        "parseval_ok": parseval_ok,
        "within_threshold": within,
        "pooled_mean_z": pooled_mean,
        "supports_hypothesis": bool(supports),
        "elapsed_s": round(elapsed, 3),
        "cells": cells,
    }
    print(f"CYCLE: Parseval {parseval_ok}/{total_cells}, |z|<=2.5 in {within}/24, "
          f"pooled mean z={pooled_mean:+.4f}, elapsed={elapsed:.1f}s -> "
          f"{'SUPPORTS' if supports else 'DOES NOT SUPPORT'} hypothesis")
    print(json.dumps(result))
    return result


if __name__ == "__main__":
    main()

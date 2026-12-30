#!/usr/bin/env python3
"""T-10268: proper m=3 factor-base decomposition coverage census.

Deterministic, stdlib-only. For 8 certified prime-order non-CM curves
E/F_p: y^2 = x^3 + a x + b with p in [503, 2003], r = |E(F_p)| prime,
j(E) not in {0, 1728}, and N = floor(r^(1/3)):

  * interval factor base F_N: the 2N affine points with the N smallest
    x-coordinates that occur on E (each x gives a negation pair +-P;
    r odd prime => no affine point has y = 0);
  * K = 30 seeded uniformly random negation-symmetric factor bases of
    the same size (N distinct x-coordinates sampled without replacement
    from the (r-1)/2 x-coordinates occurring on E).

A proper m=3 decomposition of R is an unordered triple of factor-base
points with pairwise distinct x-coordinates summing to R. There are
M_3(N) = 8*C(N,3) such triples. We compute the exact multiplicity
mult(R) over all R in E(F_p) for every factor base, verify the
conservation law sum_R mult(R) = M_3(N) and negation symmetry
mult(R) = mult(-R) for all R, and compare interval coverage
C = |{R: mult(R) >= 1}| / r and the second-moment collision ratio
rho_2 against the random-map heuristic 1 - (1 - 1/r)^M_3(N) and the
empirical control distribution (z-scores with sample sd, ddof=1).

Prints exactly one JSON object on the final stdout line.
"""
import itertools
import json
import math
import random

SEED = 10268
K_CONTROLS = 30
# Eight target field sizes spanning [503, 2003]; for each target we take
# the smallest prime p >= target, then the first (a, b) in lexicographic
# order with a, b >= 1 (so j not in {0, 1728}) whose curve order r is
# prime. Fully deterministic, no outcome-based selection.
TARGETS = [503, 700, 900, 1100, 1300, 1500, 1750, 1950]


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


def curve_points(p, a, b):
    """All affine points, grouped by x: list of (x, y) with y <= p - y,
    sorted by x. Also returns r = |E(F_p)| including the point at infinity."""
    pairs = []
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            pairs.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = next(y for y in range(1, p) if (y * y) % p == rhs)
            pairs.append((x, min(y, p - y)))
    r = 2 * len(pairs) + 1  # no y=0 points when r is odd; checked by caller
    return pairs, r


def find_curve(target):
    p = target
    while not is_prime(p):
        p += 1
    assert 503 <= p <= 2003, p
    for a in range(1, 200):
        for b in range(1, 200):
            if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                continue
            pairs, r = curve_points(p, a, b)
            if any(y == 0 for _, y in pairs):
                continue  # r would be even
            if is_prime(r):
                return p, a, b, r, pairs
    raise AssertionError("no curve found for target %d" % target)


def add(P, Q, p, a):
    """Point addition; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def multiplicity_stats(base_pairs, p, a, r, all_points):
    """Exact mult(R) for the factor base given by base_pairs [(x, y), ...]
    (each entry contributes both (x, y) and (x, -y)). Returns dict with
    conservation/symmetry checks, coverage and rho_2."""
    n = len(base_pairs)
    m3 = 8 * n * (n - 1) * (n - 2) // 6
    mult = {}
    for idxs in itertools.combinations(range(n), 3):
        pts = [base_pairs[i] for i in idxs]
        for signs in itertools.product((1, -1), repeat=3):
            s = None
            for (x, y), sg in zip(pts, signs):
                s = add(s, (x, (sg * y) % p), p, a)
            mult[s] = mult.get(s, 0) + 1
    total = sum(mult.values())
    symmetry_ok = all(mult.get(R, 0) == mult.get(neg(R, p), 0)
                      for R in all_points)
    covered = len(mult)
    collision = sum(v * (v - 1) for v in mult.values())
    rho2 = collision / (m3 * (m3 - 1) / r)
    hist = {}
    for R in all_points:
        v = mult.get(R, 0)
        hist[v] = hist.get(v, 0) + 1
    return {
        "m3": m3,
        "sum_mult": total,
        "conservation_ok": total == m3,
        "symmetry_ok": symmetry_ok,
        "covered_count": covered,
        "coverage": covered / r,
        "collision_sum": collision,
        "rho2": rho2,
        "max_mult": max(mult.values()) if mult else 0,
        "histogram": {str(k): hist[k] for k in sorted(hist)},
    }


def mean_sd(xs):
    mu = sum(xs) / len(xs)
    var = sum((x - mu) ** 2 for x in xs) / (len(xs) - 1)
    return mu, math.sqrt(var)


def main():
    rng = random.Random(SEED)
    curves = []
    all_conservation = True
    all_symmetry = True
    for target in TARGETS:
        p, a, b, r, pairs = find_curve(target)
        assert is_prime(p) and is_prime(r)
        assert a % p != 0 and b % p != 0  # j not in {0, 1728}
        assert (4 * a ** 3 + 27 * b ** 2) % p != 0
        j_inv = 1728 * 4 * a ** 3 * pow(4 * a ** 3 + 27 * b ** 2, -1, p) % p
        assert j_inv not in (0, 1728 % p)
        assert len(pairs) == (r - 1) // 2
        n = round(r ** (1.0 / 3.0))
        while (n + 1) ** 3 <= r:
            n += 1
        while n ** 3 > r:
            n -= 1
        assert n ** 3 <= r < (n + 1) ** 3
        m3 = 8 * n * (n - 1) * (n - 2) // 6
        lam = m3 / r
        assert 0.5 < lam < 4.0 / 3.0  # non-degenerate critical window
        all_points = [None]
        for x, y in pairs:
            all_points.append((x, y))
            all_points.append((x, p - y))
        assert len(all_points) == r

        interval_pairs = pairs[:n]  # N smallest occurring x-coordinates
        interval = multiplicity_stats(interval_pairs, p, a, r, all_points)

        controls = []
        for _ in range(K_CONTROLS):
            chosen = rng.sample(pairs, n)
            controls.append(multiplicity_stats(chosen, p, a, r, all_points))

        for st in [interval] + controls:
            all_conservation &= st["conservation_ok"]
            all_symmetry &= st["symmetry_ok"]

        cov_mu, cov_sd = mean_sd([c["coverage"] for c in controls])
        rho_mu, rho_sd = mean_sd([c["rho2"] for c in controls])
        heuristic = 1.0 - (1.0 - 1.0 / r) ** m3
        z_cov = (interval["coverage"] - cov_mu) / cov_sd
        z_rho = (interval["rho2"] - rho_mu) / rho_sd
        z_heur = (interval["coverage"] - heuristic) / cov_sd

        curves.append({
            "p": p, "a": a, "b": b, "r": r, "N": n, "M3": m3,
            "lambda": round(lam, 6),
            "interval_x": [x for x, _ in interval_pairs],
            "interval": {
                "covered_count": interval["covered_count"],
                "coverage": round(interval["coverage"], 6),
                "rho2": round(interval["rho2"], 6),
                "collision_sum": interval["collision_sum"],
                "max_mult": interval["max_mult"],
                "histogram": interval["histogram"],
            },
            "heuristic_coverage": round(heuristic, 6),
            "controls": {
                "K": K_CONTROLS,
                "coverage_mean": round(cov_mu, 6),
                "coverage_sd": round(cov_sd, 6),
                "coverage_min": round(min(c["coverage"] for c in controls), 6),
                "coverage_max": round(max(c["coverage"] for c in controls), 6),
                "rho2_mean": round(rho_mu, 6),
                "rho2_sd": round(rho_sd, 6),
                "rho2_min": round(min(c["rho2"] for c in controls), 6),
                "rho2_max": round(max(c["rho2"] for c in controls), 6),
            },
            "z_coverage": round(z_cov, 4),
            "z_rho2": round(z_rho, 4),
            "z_coverage_vs_heuristic_in_control_sd": round(z_heur, 4),
            "_z_cov_raw": z_cov, "_z_rho_raw": z_rho, "_z_heur_raw": z_heur,
            "_rho2_raw": interval["rho2"],
        })

    n_curves = len(curves)
    cov_pass = sum(1 for c in curves if abs(c["_z_cov_raw"]) <= 2.5)
    heur_pass = sum(1 for c in curves if abs(c["_z_heur_raw"]) <= 2.5)
    rho_range_pass = sum(1 for c in curves if 0.85 <= c["_rho2_raw"] <= 1.15)
    rho_z_pass = sum(1 for c in curves if abs(c["_z_rho_raw"]) <= 2.5)
    mean_z_cov = sum(c["_z_cov_raw"] for c in curves) / n_curves
    mean_z_rho = sum(c["_z_rho_raw"] for c in curves) / n_curves
    need = n_curves - 1  # at least 7/8
    supported = (
        all_conservation and all_symmetry
        and cov_pass >= need and heur_pass >= need
        and abs(mean_z_cov) <= 1.0
        and rho_range_pass >= need and rho_z_pass >= need
    )
    for c in curves:
        for k in [k for k in c if k.startswith("_")]:
            del c[k]

    result = {
        "ok": True,
        "seed": SEED,
        "curves_tested": n_curves,
        "controls_per_curve": K_CONTROLS,
        "factor_bases_checked": n_curves * (K_CONTROLS + 1),
        "conservation_ok_all": bool(all_conservation),
        "negation_symmetry_ok_all": bool(all_symmetry),
        "coverage_z_within_2p5": "%d/%d" % (cov_pass, n_curves),
        "coverage_vs_heuristic_within_2p5_sd": "%d/%d" % (heur_pass, n_curves),
        "rho2_in_0p85_1p15": "%d/%d" % (rho_range_pass, n_curves),
        "rho2_z_within_2p5": "%d/%d" % (rho_z_pass, n_curves),
        "pooled_mean_z_coverage": round(mean_z_cov, 4),
        "pooled_mean_z_rho2": round(mean_z_rho, 4),
        "hypothesis_supported": bool(supported),
        "curves": curves,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

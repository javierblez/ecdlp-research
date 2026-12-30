#!/usr/bin/env python3
"""T-10274: Proper m=3 interval vs random factor-base coverage at larger N.

Deterministic, stdlib-only census extending T-10268 / S-11135 to larger
prime-order curves. For each of 8 target field sizes we take the smallest
prime p >= target, then the first (a, b) in lexicographic order with
1 <= a, b < p whose short-Weierstrass curve E/F_p: y^2 = x^3 + a x + b
has prime order r = |E(F_p)| (exact point count by enumerating all x).
Since a, b != 0 mod p, j(E) is not in {0, 1728}, and r odd prime implies
no affine point has y = 0.

With N = floor(r^(1/3)) (asserted N^3 <= r < (N+1)^3), the interval
factor base F_N is the 2N affine points with the N smallest x-coordinates
occurring on E. Each of K = 30 controls per curve samples N distinct
x-coordinates uniformly without replacement from the (r-1)/2 occurring
x-coordinates using one deterministic RNG stream across curves in order,
giving a uniformly random negation-symmetric factor base of size 2N.

A proper m=3 decomposition is an unordered triple of factor-base points
with pairwise distinct x-coordinates; there are M_3(N) = 8*C(N,3) of them.
We compute exact multiplicities over all r group elements. Because r is
prime the group is cyclic; we build an exact discrete-log table from a
generator and count exponent sums modulo r, with a direct point-addition
cross-check on the smallest curve. We verify conservation
sum_R mult(R) = M_3(N) and negation symmetry mult(R) = mult(-R) for all R,
then report coverage C = |{R: mult(R) >= 1}|/r, the heuristic
1 - (1 - 1/r)^M_3(N), rho_2 = sum_R mult(R)(mult(R)-1)/(M_3(N)(M_3(N)-1)/r),
and z-scores against the control mean and sample sd (ddof=1).

Prints exactly one compact JSON object on the final stdout line.
"""
import itertools
import json
import math
import random

SEED = 10274
K_CONTROLS = 30
TARGETS = [8000, 10500, 13000, 16000, 19000, 22000, 25500, 29500]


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


def sqrt_table(p):
    """sqrt_tab[q] = the smaller y in [1,(p-1)/2] with y^2 = q mod p,
    or -1 if q is a non-residue or 0."""
    tab = [-1] * p
    for y in range(1, (p + 1) // 2):
        tab[(y * y) % p] = y
    return tab


def count_and_pairs(p, a, b, stab):
    """Exact point count and all affine x-coordinates (with smaller y)."""
    pairs = []
    affine = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            affine += 1  # y = 0, would make order even
        else:
            y = stab[rhs]
            if y != -1:
                affine += 2
                pairs.append((x, y))
    return pairs, 1 + affine


def find_curve(target):
    p = target
    while not is_prime(p):
        p += 1
    stab = sqrt_table(p)
    for a in range(1, 200):
        for b in range(1, 200):
            if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                continue
            pairs, r = count_and_pairs(p, a, b, stab)
            if len(pairs) * 2 + 1 != r:
                continue  # y = 0 point present, order even
            if is_prime(r):
                return p, a, b, r, pairs
    raise AssertionError("no curve found for target %d" % target)


def add(P, Q, p, a):
    """Elliptic-curve point addition; None is the point at infinity."""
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


def build_dlog_table(p, a, r, pairs):
    """Since r is prime, any non-O point G generates E(F_p).
    Returns (G, exp_map) where exp_map[None]=0 and exp_map[[e]G]=e."""
    G = pairs[0]
    exp_map = {None: 0}
    cur = None
    for e in range(1, r):
        cur = add(cur, G, p, a)
        exp_map[cur] = e
    assert len(exp_map) == r
    return G, exp_map


def stats_from_exps(exps, r):
    """Exact mult(R) over all r elements given factor-base exponents."""
    n = len(exps)
    m3 = 8 * n * (n - 1) * (n - 2) // 6
    counts = [0] * r
    for i in range(n - 2):
        ei = exps[i]
        for j in range(i + 1, n - 1):
            ej = exps[j]
            pij = (ei + ej) % r
            mij = (ei - ej) % r
            for k in range(j + 1, n):
                ek = exps[k]
                for s in ((pij + ek) % r, (pij - ek) % r,
                          (mij + ek) % r, (mij - ek) % r):
                    counts[s] += 1
                    counts[(r - s) % r] += 1
    total = sum(counts)
    symmetry_ok = all(counts[e] == counts[(r - e) % r] for e in range(r))
    covered = sum(1 for c in counts if c > 0)
    collision = sum(c * (c - 1) for c in counts)
    rho2 = collision / (m3 * (m3 - 1) / r)
    hist = {}
    for c in counts:
        hist[c] = hist.get(c, 0) + 1
    return {
        "m3": m3,
        "sum_mult": total,
        "conservation_ok": total == m3,
        "symmetry_ok": symmetry_ok,
        "covered_count": covered,
        "coverage": covered / r,
        "collision_sum": collision,
        "rho2": rho2,
        "max_mult": max(counts),
        "histogram": {str(k): hist[k] for k in sorted(hist)},
        "counts": counts,
    }


def mean_sd(xs):
    mu = sum(xs) / len(xs)
    var = sum((x - mu) ** 2 for x in xs) / (len(xs) - 1)
    return mu, math.sqrt(var)


def direct_cross_check(p, a, r, interval_pairs, exp_map, counts):
    """Independent full direct point-addition census of the interval base,
    compared element-by-element with the exponent-sum census."""
    base = interval_pairs
    mult = {}
    for idxs in itertools.combinations(range(len(base)), 3):
        pts = [base[i] for i in idxs]
        for signs in itertools.product((1, -1), repeat=3):
            s = None
            for (x, y), sg in zip(pts, signs):
                s = add(s, (x, (sg * y) % p), p, a)
            e = exp_map[s]
            mult[e] = mult.get(e, 0) + 1
    return all(mult.get(e, 0) == counts[e] for e in range(r))


def main():
    rng = random.Random(SEED)
    curves = []
    all_conservation = True
    all_symmetry = True
    cross_check_ok = True
    for ci, target in enumerate(TARGETS):
        p, a, b, r, pairs = find_curve(target)
        assert 8000 <= p <= 30000, p
        assert is_prime(p) and is_prime(r)
        assert a % p != 0 and b % p != 0
        assert (4 * a ** 3 + 27 * b ** 2) % p != 0
        j_inv = 1728 * 4 * a ** 3 * pow(4 * a ** 3 + 27 * b ** 2, -1, p) % p
        assert j_inv not in (0, 1728 % p)  # non-CM
        assert len(pairs) == (r - 1) // 2
        n = round(r ** (1.0 / 3.0))
        while (n + 1) ** 3 <= r:
            n += 1
        while n ** 3 > r:
            n -= 1
        assert n ** 3 <= r < (n + 1) ** 3
        m3 = 8 * n * (n - 1) * (n - 2) // 6
        lam = m3 / r
        assert 0.5 < lam < 4.0 / 3.0

        G, exp_map = build_dlog_table(p, a, r, pairs)
        exp_by_x = {x: exp_map[(x, y)] for x, y in pairs}

        interval_pairs = pairs[:n]  # N smallest occurring x-coordinates
        interval_x = [x for x, _ in interval_pairs]
        interval_exps = [exp_by_x[x] for x in interval_x]
        interval = stats_from_exps(interval_exps, r)

        if ci == 0:
            cross_check_ok = direct_cross_check(
                p, a, r, interval_pairs, exp_map, interval["counts"])

        controls = []
        for _ in range(K_CONTROLS):
            chosen = rng.sample(pairs, n)
            exps = [exp_by_x[x] for x, _ in chosen]
            controls.append(stats_from_exps(exps, r))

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
            "interval_x": interval_x,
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
    # T-10274 hypothesis: pooled mean z_C within +-1.0 and per-curve
    # |z_C| <= 2.5 on at least 7/8 curves (plus exact conservation/symmetry).
    supported = (
        all_conservation and all_symmetry and cross_check_ok
        and cov_pass >= need and abs(mean_z_cov) <= 1.0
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
        "direct_cross_check_ok": bool(cross_check_ok),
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

#!/usr/bin/env python3
"""T-10899: exact origin-slope (y/x mod p) S_3 relation and F_r-rank census.

Pure standard-library, deterministic verifier for the six prime-order curves
E_i/F_{p_i}: y^2 = x^3 + x + b_i listed in the task.  For each curve it:
  1. certifies p_i, r_i prime, nonsingularity, and exact group order r_i by
     direct Legendre point counting;
  2. builds the minimal-threshold origin-slope factor base F_i, verifies exact
     negation symmetry, and records B_i, M_i and m_i = M_i/2;
  3. enumerates every unordered distinct S_3 relation triple exactly using the
     group law, cross-checks P1+P2+P3=O and S_3(x1,x2,x3)=0 mod p_i on every
     factor-base and control relation, partitions F_i relations into
     ray-collinear and non-ray triples, and independently verifies the ray
     mechanism against the full splitting census of the line cubics
     x^3 - s^2 x^2 + x + b_i;
  4. computes exact F_{r_i}-ranks of the signed incidence matrices over
     canonical negation-pair representatives (y < p_i/2) for total and
     non-ray relation sets;
  5. compares against K=40 seeded uniform random negation-symmetric control
     factor bases of matching size M_i per curve, reporting per-curve z-scores
     and pooled Z-scores and evaluating the three stated threshold clauses.

The final stdout line is a single JSON object prefixed by ECDLP_RESULT_JSON:.
Exit status is 0 iff all mathematical invariant checks pass.
"""
import json
import math
import random
import time

CURVES = [
    (1009, 14, 1013),
    (1201, 26, 1153),
    (1409, 3, 1453),
    (1601, 48, 1553),
    (1801, 17, 1759),
    (2003, 20, 2083),
]
A = 1
K = 40
BASE_SEED = 20270101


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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_table(p):
    """Map each quadratic residue to one square root (the smaller root)."""
    tab = {}
    for y in range(1, (p + 1) // 2):
        tab.setdefault((y * y) % p, y)
    return tab


def enumerate_points(p, b):
    """All affine points of y^2 = x^3 + x + b over F_p."""
    sq = sqrt_table(p)
    pts = []
    for x in range(p):
        rhs = (x * x * x + A * x + b) % p
        if rhs in sq:
            y = sq[rhs]
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return pts


def add(P, Q, p, b):
    """Exact affine group law on y^2 = x^3 + A*x + b; None is O."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        den = (2 * y1) % p
        lam = (3 * x1 * x1 + A) * pow(den, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def neg(P, p):
    return (P[0], (-P[1]) % p)


def s3_value(x1, x2, x3, p, b):
    """Semaev S_3 for y^2 = x^3 + A*x + b (A=1)."""
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
    e3 = (x1 * x2 * x3) % p
    return ((e2 - A) ** 2 - 4 * e1 * (e3 + b)) % p


def slope(P, p):
    return P[1] * pow(P[0], p - 2, p) % p


def absbal(u, p):
    u %= p
    return min(u, p - u)


def canonical_rep(P, p):
    """Canonical representative of {P,-P} with y < p/2."""
    return P if 2 * P[1] < p else neg(P, p)


def enumerate_triples(F, p, b, check_s3=True):
    """All unordered distinct triples {P1,P2,P3} subset F with sum O."""
    idx = {P: i for i, P in enumerate(F)}
    triples = []
    n = len(F)
    for i in range(n):
        P = F[i]
        for j in range(i + 1, n):
            Q = F[j]
            R = add(P, Q, p, b)
            if R is None:
                continue
            P3 = neg(R, p)
            k = idx.get(P3)
            if k is None or k <= j:
                continue
            triples.append((i, j, k))
            if check_s3:
                if add(add(P, Q, p, b), P3, p, b) is not None:
                    raise AssertionError("group-law triple sum violated")
                if s3_value(P[0], Q[0], P3[0], p, b) != 0:
                    raise AssertionError("Semaev S_3 violated")
    return triples


def rank_mod_p(rows, ncols, r):
    """Exact rank of sparse/dense rows over F_r by Gaussian elimination."""
    basis = {}
    rank = 0
    for row_in in rows:
        row = [v % r for v in row_in]
        for col in range(ncols):
            if row[col] == 0:
                continue
            if col in basis:
                brow = basis[col]
                factor = row[col]  # pivot normalized to 1
                if factor:
                    row = [(row[c] - factor * brow[c]) % r for c in range(ncols)]
            else:
                inv = pow(row[col], r - 2, r)
                row = [(v * inv) % r for v in row]
                basis[col] = row
                rank += 1
                break
    return rank


def relation_rows(triples, F, p, col_of, r):
    rows = []
    for (i, j, k) in triples:
        row = [0] * len(col_of)
        for idx in (i, j, k):
            P = F[idx]
            C = canonical_rep(P, p)
            c = col_of[C]
            sign = 1 if P == C else -1
            row[c] = (row[c] + sign) % r
        rows.append(row)
    return rows


def build_factor_base(pts, p, r, fixed_size=None, rng=None):
    """Build origin-slope base (fixed_size None) or random control (size fixed_size)."""
    if fixed_size is None:
        target = 2 * math.isqrt(r)
        if math.isqrt(r) ** 2 < r:
            target += 2  # 2 * ceil(sqrt(r))
        by_abs = []
        for P in pts:
            if P[0] == 0:
                continue
            u = absbal(slope(P, p), p)
            by_abs.append((u, P))
        # smallest B with count >= target
        counts = {}
        for u, _ in by_abs:
            counts[u] = counts.get(u, 0) + 1
        cum = 0
        B = None
        for u in sorted(counts):
            cum += counts[u]
            if cum >= target:
                B = u
                break
        F = sorted([P for u, P in by_abs if u <= B], key=lambda t: (t[0], t[1]))
        return F, B, target
    # uniform random subset of negation pairs
    pairs = []
    seen = set()
    for P in pts:
        C = canonical_rep(P, p)
        if C not in seen:
            seen.add(C)
            pairs.append(C)
    pairs.sort()
    m = fixed_size // 2
    chosen = rng.sample(pairs, m)
    F = []
    for C in chosen:
        F.append(C)
        F.append(neg(C, p))
    F.sort(key=lambda t: (t[0], t[1]))
    return F, None, fixed_size


def line_cubic_splits(s, p, b):
    """Return the sorted distinct roots of x^3 - s^2 x^2 + x + b if split."""
    s2 = (s * s) % p
    roots = []
    for x in range(p):
        if (x * x * x - s2 * x * x + A * x + b) % p == 0:
            roots.append(x)
    return roots if len(roots) == 3 else None


def zscore(x, vals):
    n = len(vals)
    mean = sum(vals) / n
    if n > 1:
        var = sum((v - mean) ** 2 for v in vals) / (n - 1)
        sd = math.sqrt(var)
    else:
        sd = 0.0
    if sd == 0.0:
        return (0.0 if x == mean else None), mean, sd
    return (x - mean) / sd, mean, sd


def analyze_curve(p, b, r):
    violations = []
    if not is_prime(p):
        violations.append(f"p={p} not prime")
    if not is_prime(r):
        violations.append(f"r={r} not prime")
    if (4 * A ** 3 + 27 * b * b) % p == 0:
        violations.append("singular curve")

    pts = enumerate_points(p, b)
    # exact point count from Legendre symbols, independent of enumeration
    count = 1 + sum(1 + legendre(x * x * x + A * x + b, p) for x in range(p))
    if count != r:
        violations.append(f"point count {count} != r={r}")
    if len(pts) != r - 1:
        violations.append(f"enumerated affine points {len(pts)} != r-1={r-1}")
    if len(set(pts)) != len(pts):
        violations.append("duplicate point in enumeration")

    F, B, target = build_factor_base(pts, p, r)
    M = len(F)
    m = M // 2
    if M != 2 * m:
        violations.append("factor base size not even")
    if M < target:
        violations.append(f"M={M} < target={target}")
    # minimality of B: count at B-1 must be below target
    if B is not None and B > 1:
        prev = sum(1 for P in pts if P[0] != 0 and absbal(slope(P, p), p) <= B - 1)
        if prev >= target:
            violations.append("B not minimal")
    # exact negation symmetry
    Fset = set(F)
    for P in F:
        if neg(P, p) not in Fset:
            violations.append(f"negation symmetry failed at {P}")
            break
    # all slopes within B and x != 0
    for P in F:
        if P[0] == 0 or absbal(slope(P, p), p) > B:
            violations.append(f"factor base membership failed at {P}")
            break

    triples = enumerate_triples(F, p, b, check_s3=True)
    slopes_F = {P: slope(P, p) for P in F}
    ray, nonray = [], []
    for t in triples:
        i, j, k = t
        sl = {slopes_F[F[i]], slopes_F[F[j]], slopes_F[F[k]]}
        if len(sl) == 1:
            ray.append(t)
        else:
            nonray.append(t)

    # independent ray mechanism census: slopes of size 3 in F and splitting cubics
    slope_groups = {}
    for P in F:
        slope_groups.setdefault(slopes_F[P], []).append(P)
    group_sizes = sorted(set(len(v) for v in slope_groups.values()))
    if any(sz > 3 for sz in group_sizes):
        violations.append("more than 3 factor-base points on a line through origin")
    ray_groups = [s for s, v in slope_groups.items() if len(v) == 3]
    if len(ray_groups) != len(ray):
        violations.append(f"ray triple count {len(ray)} != 3-point slope groups {len(ray_groups)}")
    # every 3-point slope group sums to O and satisfies S3
    for s in ray_groups:
        g = slope_groups[s]
        if add(add(g[0], g[1], p, b), g[2], p, b) is not None:
            violations.append(f"ray slope group {s} does not sum to O")
        roots = line_cubic_splits(s, p, b)
        want = sorted(P[0] for P in g)
        if roots != want:
            violations.append(f"line cubic roots mismatch at slope {s}")
    # complete splitting census for |s| <= B (all nonzero slopes)
    expected_ray = 0
    for u in range(1, B + 1):
        roots_pos = line_cubic_splits(u, p, b)
        if roots_pos is not None:
            expected_ray += 2  # slope u and slope -u
    if expected_ray != len(ray):
        violations.append(f"expected {expected_ray} ray triples from cubic splitting, got {len(ray)}")

    # column map over canonical negation-pair representatives
    reps = sorted({canonical_rep(P, p) for P in F})
    if len(reps) != m:
        violations.append("canonical rep count != M/2")
    col_of = {C: i for i, C in enumerate(reps)}
    rk_tot = rank_mod_p(relation_rows(triples, F, p, col_of, r), m, r)
    rk_nonray = rank_mod_p(relation_rows(nonray, F, p, col_of, r), m, r)
    rk_ray = rank_mod_p(relation_rows(ray, F, p, col_of, r), m, r)

    # controls
    ctrl_Rtot, ctrl_Rnonray, ctrl_Rray = [], [], []
    ctrl_rktot, ctrl_rknonray = [], []
    ctrl_max_no_x0 = True
    ctrl_ray_total = 0
    for k in range(K):
        rng = random.Random(BASE_SEED + 100000 * p + 1000 * b + k)
        Fc, _, _ = build_factor_base(pts, p, r, fixed_size=M, rng=rng)
        if len(Fc) != M:
            violations.append(f"control {k} size mismatch")
        Fcset = set(Fc)
        if any(neg(P, p) not in Fcset for P in Fc):
            violations.append(f"control {k} negation symmetry failed")
        if any(P[0] == 0 for P in Fc):
            ctrl_max_no_x0 = False
        triples_c = enumerate_triples(Fc, p, b, check_s3=True)
        sl_c = {P: (slope(P, p) if P[0] != 0 else None) for P in Fc}
        ray_c, nonray_c = [], []
        for t in triples_c:
            i, j, kk = t
            sl = {sl_c[Fc[i]], sl_c[Fc[j]], sl_c[Fc[kk]]}
            if None not in sl and len(sl) == 1:
                ray_c.append(t)
            else:
                nonray_c.append(t)
        reps_c = sorted({canonical_rep(P, p) for P in Fc})
        col_c = {C: i for i, C in enumerate(reps_c)}
        rkt_c = rank_mod_p(relation_rows(triples_c, Fc, p, col_c, r), m, r)
        rkn_c = rank_mod_p(relation_rows(nonray_c, Fc, p, col_c, r), m, r)
        ctrl_Rtot.append(len(triples_c))
        ctrl_Rnonray.append(len(nonray_c))
        ctrl_Rray.append(len(ray_c))
        ctrl_ray_total += len(ray_c)
        ctrl_rktot.append(rkt_c)
        ctrl_rknonray.append(rkn_c)

    stats = {}
    for name, obs, vals in [
        ("R_tot", len(triples), ctrl_Rtot),
        ("R_nonray", len(nonray), ctrl_Rnonray),
        ("rk_tot", rk_tot, ctrl_rktot),
        ("rk_nonray", rk_nonray, ctrl_rknonray),
    ]:
        z, mean, sd = zscore(obs, vals)
        stats[name] = {
            "observed": obs,
            "control_mean": mean,
            "control_sd": sd,
            "z": z,
        }

    return {
        "p": p, "b": b, "r": r,
        "nonsingular": (4 * A ** 3 + 27 * b * b) % p != 0,
        "group_order": count,
        "affine_points": len(pts),
        "target_M": target,
        "B": B,
        "M": M,
        "m": m,
        "R_tot": len(triples),
        "R_ray": len(ray),
        "R_nonray": len(nonray),
        "rk_tot": rk_tot,
        "rk_nonray": rk_nonray,
        "rk_ray": rk_ray,
        "ray_slope_groups": len(ray_groups),
        "expected_ray_from_splitting": expected_ray,
        "slope_group_sizes": group_sizes,
        "controls": {
            "K": K,
            "seed_formula": "BASE_SEED + 100000*p + 1000*b + k",
            "BASE_SEED": BASE_SEED,
            "R_tot": ctrl_Rtot,
            "R_ray_total": ctrl_ray_total,
            "R_nonray": ctrl_Rnonray,
            "rk_tot": ctrl_rktot,
            "rk_nonray": ctrl_rknonray,
            "all_controls_no_x0": ctrl_max_no_x0,
        },
        "stats": stats,
        "violations": violations,
    }


def main():
    t0 = time.time()
    curves = []
    all_violations = []
    for p, b, r in CURVES:
        res = analyze_curve(p, b, r)
        curves.append(res)
        all_violations.extend(f"p={p}: {v}" for v in res["violations"])

    # pooled Z scores
    pooled = {}
    for metric in ("R_tot", "R_nonray", "rk_tot", "rk_nonray"):
        zs = [c["stats"][metric]["z"] for c in curves]
        if any(z is None for z in zs):
            pooled[metric] = None
        else:
            pooled[metric] = sum(zs) / math.sqrt(6)
    max_abs_z = {}
    for metric in ("R_tot", "R_nonray", "rk_tot", "rk_nonray"):
        zs = [c["stats"][metric]["z"] for c in curves]
        max_abs_z[metric] = None if any(z is None for z in zs) else max(abs(z) for z in zs)

    clauses = {
        "clause1_Zpool_Rtot_gt_3": (pooled["R_tot"] is not None and pooled["R_tot"] > 3.0),
        "clause2_max_abs_z_Rnonray_le_3": (max_abs_z["R_nonray"] is not None and max_abs_z["R_nonray"] <= 3.0),
        "clause2_abs_Zpool_Rnonray_le_2_5": (pooled["R_nonray"] is not None and abs(pooled["R_nonray"]) <= 2.5),
        "clause3_Zpool_rktot_gt_2_5": (pooled["rk_tot"] is not None and pooled["rk_tot"] > 2.5),
        "clause3_abs_Zpool_rknonray_le_2_5": (pooled["rk_nonray"] is not None and abs(pooled["rk_nonray"]) <= 2.5),
        "all_invariants_zero_violations": len(all_violations) == 0,
    }
    hypothesis_supported = all(clauses.values())

    compact = {
        "ok": len(all_violations) == 0,
        "task": "T-10899",
        "K": K,
        "curves": len(curves),
        "pooled_Z": pooled,
        "max_abs_z": max_abs_z,
        "clauses": clauses,
        "hypothesis_supported": hypothesis_supported,
        "verdict": "supports" if hypothesis_supported else "refutes",
        "violations": all_violations[:20],
        "runtime_s": round(time.time() - t0, 2),
    }
    # Persist full per-curve data for audit/reproducibility.
    with open("results_t10899.json", "w") as f:
        json.dump({"compact": compact, "curves": curves}, f, sort_keys=True, indent=1)

    for c in curves:
        print(
            f"p={c['p']} r={c['r']} B={c['B']} M={c['M']} m={c['m']} "
            f"R_tot={c['R_tot']} R_ray={c['R_ray']} R_nonray={c['R_nonray']} "
            f"rk_tot={c['rk_tot']} rk_nonray={c['rk_nonray']} "
            f"z_Rtot={c['stats']['R_tot']['z']:.4f} "
            f"z_Rnonray={c['stats']['R_nonray']['z']:.4f} "
            f"z_rktot={c['stats']['rk_tot']['z']:.4f} "
            f"z_rknonray={c['stats']['rk_nonray']['z']:.4f}"
        )
    print("POOLED_Z: " + json.dumps(pooled, sort_keys=True))
    print("CLAUSES: " + json.dumps(clauses, sort_keys=True))
    if all_violations:
        print("VIOLATIONS: " + json.dumps(all_violations[:20]))
    print("ECDLP_RESULT_JSON: " + json.dumps(compact, sort_keys=True))
    return 0 if compact["ok"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

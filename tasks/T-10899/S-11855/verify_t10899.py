#!/usr/bin/env python3
"""Exact census for T-10899.

Origin-slope (y/x mod p) factor bases on six prime-order curves
E_i/F_{p_i}: y^2 = x^3 + x + b_i.
Enumerates exact S_3 relations (P1+P2+P3=O, distinct), splits into
ray-collinear and non-ray, computes F_{r_i}-ranks of signed incidence
matrices over canonical negation-pair representatives, and compares
against K=40 uniformly random negation-symmetric controls per curve.
Pure Python 3 standard library only. Deterministic (seed = 20270101 + p).
"""

import json
import math
import random
import sys
import time

CURVES = [
    (1009, 14, 1013),
    (1201, 26, 1153),
    (1409, 3, 1453),
    (1601, 48, 1553),
    (1801, 17, 1759),
    (2003, 20, 2083),
]
K_CONTROLS = 40
SEED_BASE = 20270101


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


def inv_mod(a, p):
    return pow(a % p, p - 2, p)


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
        # doubling (a = 1)
        lam = (3 * x1 * x1 + 1) * inv_mod(2 * y1, p) % p
    else:
        lam = (y2 - y1) * inv_mod(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def points_on_curve(p, b):
    """All affine points (x, y) with y^2 = x^3 + x + b mod p."""
    sqrt_table = {}
    for y in range(1, (p + 1) // 2):
        sqrt_table[y * y % p] = y
    pts = []
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif rhs in sqrt_table:
            y = sqrt_table[rhs]
            pts.append((x, y))
            pts.append((x, (-y) % p))
    return pts


def group_order_bruteforce(p, b):
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def semi_s3(x1, x2, x3, p, a=1, b=0):
    """Semaev S_3(x1,x2,x3) for y^2 = x^3 + a x + b."""
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
    e3 = (x1 * x2 % p) * x3 % p
    return ((e2 - a) * (e2 - a) - 4 * e1 % p * ((e3 + b) % p)) % p


def build_origin_base(p, b, pts, r):
    """Minimal B >= 1 with |F| >= 2*ceil(sqrt(r)), F = {x != 0, |y/x|_bal <= B}."""
    k = math.isqrt(r)
    if k * k < r:
        k += 1
    target = 2 * k
    # balanced absolute residue of u in [0,p-1]
    slopes = []
    for (x, y) in pts:
        if y == 0 or x == 0:
            continue
        s = y * inv_mod(x, p) % p
        b_abs = min(s, p - s)
        slopes.append((b_abs, x, y, s))
    B = 1
    max_abs = max(t[0] for t in slopes)
    while B <= max_abs:
        fb = [(x, y) for (ba, x, y, s) in slopes if ba <= B]
        if len(fb) >= target:
            break
        B += 1
    fb.sort()
    return B, fb


def slope_of(P, p):
    x, y = P
    return y * inv_mod(x, p) % p


def enumerate_relations(fb, p):
    """Return list of (i,j,k) index triples i<j<k with P_i+P_j+P_k=O."""
    pos = {P: i for i, P in enumerate(fb)}
    n = len(fb)
    rels = []
    for i in range(n):
        Pi = fb[i]
        for j in range(i + 1, n):
            Pj = fb[j]
            P3 = ec_neg(ec_add(Pi, Pj, p), p)
            if P3 is None:
                continue
            k = pos.get(P3)
            if k is not None and k > j:
                rels.append((i, j, k))
    return rels


def rank_mod_rows(rows, ncols, mod):
    """Exact rank over F_mod of list of sparse rows (dict col->val) or dense lists."""
    # dense Gaussian elimination
    mat = []
    for row in rows:
        if isinstance(row, dict):
            vec = [0] * ncols
            for c, v in row.items():
                vec[c] = v % mod
        else:
            vec = [v % mod for v in row]
        mat.append(vec)
    rank = 0
    nrows = len(mat)
    for col in range(ncols):
        piv = None
        for rr in range(rank, nrows):
            if mat[rr][col] % mod != 0:
                piv = rr
                break
        if piv is None:
            continue
        mat[rank], mat[piv] = mat[piv], mat[rank]
        invp = pow(mat[rank][col], mod - 2, mod)
        prow = mat[rank]
        for c in range(col, ncols):
            prow[c] = prow[c] * invp % mod
        for rr in range(rank + 1, nrows):
            f = mat[rr][col]
            if f:
                rowr = mat[rr]
                for c in range(col, ncols):
                    rowr[c] = (rowr[c] - f * prow[c]) % mod
        rank += 1
        if rank == nrows:
            break
    return rank


def analyze_base(fb, p, r, b, curve_is_origin=False, want_nonray=True):
    """Compute relation counts, ray split, ranks, violation counts."""
    n = len(fb)
    # canonical negation-pair representatives: y < p/2 (y != 0)
    canon_key_to_id = {}
    pair_id = {}
    for P in fb:
        x, y = P
        key = (x, y) if y < p / 2 else (x, (-y) % p)
        if key not in canon_key_to_id:
            canon_key_to_id[key] = len(canon_key_to_id)
        pair_id[P] = canon_key_to_id[key]
    m_pairs = len(canon_key_to_id)

    rels = enumerate_relations(fb, p)
    violation = 0
    ray_rels = []
    nonray_rels = []
    rows_all = []
    rows_nonray = []
    for (i, j, k) in rels:
        P1, P2, P3 = fb[i], fb[j], fb[k]
        # group-law check
        s = ec_add(ec_add(P1, P2, p), P3, p)
        if s is not None:
            violation += 1
        xs = [P1[0], P2[0], P3[0]]
        if len(set(xs)) == 3:
            if semi_s3(xs[0], xs[1], xs[2], p, 1, b) != 0:
                violation += 1
        else:
            # distinct points with repeated x would be negatives -> impossible in valid triple
            violation += 1
        is_ray = curve_is_origin and (slope_of(P1, p) == slope_of(P2, p) == slope_of(P3, p))
        # signed incidence row
        row = {}
        for P in (P1, P2, P3):
            pid = pair_id[P]
            sign = 1 if P[1] < p / 2 else -1
            row[pid] = sign
        rows_all.append(row)
        if is_ray:
            ray_rels.append((i, j, k))
        else:
            nonray_rels.append((i, j, k))
            rows_nonray.append(row)
    rk_all = rank_mod_rows(rows_all, m_pairs, r)
    rk_nonray = rank_mod_rows(rows_nonray, m_pairs, r) if want_nonray else None

    # also verify negation closure and even size
    fb_set = set(fb)
    neg_closed = all(ec_neg(P, p) in fb_set for P in fb)
    return {
        "M": n,
        "m_pairs": m_pairs,
        "R_tot": len(rels),
        "R_ray": len(ray_rels),
        "R_nonray": len(nonray_rels),
        "rk_tot": rk_all,
        "rk_nonray": rk_nonray,
        "violations": violation,
        "neg_closed": neg_closed,
    }


def mean_std(vals):
    n = len(vals)
    mu = sum(vals) / n
    var = sum((v - mu) ** 2 for v in vals) / (n - 1)  # sample variance
    return mu, math.sqrt(var)


def main():
    t0 = time.time()
    out_curves = []
    total_violations = 0
    total_controls = 0
    # accumulate per-curve z for the four quantities
    z_tot = []
    z_non = []
    z_rk_tot = []
    z_rk_non = []
    curve_details = []

    for (p, b, r_expected) in CURVES:
        # 1. certify curve
        assert is_prime(p), p
        assert (4 + 27 * b * b) % p != 0, (p, b)
        order = group_order_bruteforce(p, b)
        assert order == r_expected, (p, order, r_expected)
        assert is_prime(order), order
        pts = points_on_curve(p, b)
        assert len(pts) + 1 == order
        # verify every point killed by r (group order is prime = r, so sufficient check a few + all)
        for P in pts:
            assert ec_add(P, None, p) == P
        # spot check r*P=O for a generator-like subset (all points)
        for P in pts:
            Q = None
            R = P
            e = order
            # fast scalar mult
            while e:
                if e & 1:
                    Q = ec_add(Q, R, p)
                R = ec_add(R, R, p)
                e >>= 1
            assert Q is None, (p, P)
        # 2. origin-slope factor base
        B, fb = build_origin_base(p, b, pts, r_expected)
        target = 2 * math.ceil(math.sqrt(r_expected))
        assert len(fb) >= target
        # minimality: at B-1 star size < target
        if B > 1:
            prev = [P for P in pts if P[1] != 0 and P[0] != 0
                    and min(P[1] * inv_mod(P[0], p) % p,
                            p - (P[1] * inv_mod(P[0], p) % p)) <= B - 1]
            assert len(prev) < target, (p, B, len(prev), target)
        obs = analyze_base(fb, p, r_expected, b, curve_is_origin=True)
        assert obs["neg_closed"]
        assert obs["M"] % 2 == 0
        assert obs["violations"] == 0
        total_violations += obs["violations"]

        # check every ray-collinear triple in F is indeed a relation, and count via slopes
        slope_groups = {}
        for P in fb:
            slope_groups.setdefault(slope_of(P, p), []).append(P)
        ray_from_slopes = sum(
            (len(g) * (len(g) - 1) * (len(g) - 2)) // 6
            for g in slope_groups.values() if len(g) >= 3
        )
        assert ray_from_slopes == obs["R_ray"], (p, ray_from_slopes, obs["R_ray"])

        # 3. controls: negation pairs of E(F_p)\{O}, canonical reps y < p/2
        canon_reps = {}
        for P in pts:
            x, y = P
            key = (x, y) if y < p / 2 else (x, (-y) % p)
            canon_reps[key] = True
        all_pairs = sorted(canon_reps.keys())
        assert len(all_pairs) == (r_expected - 1) // 2
        m = obs["M"] // 2
        rng = random.Random(SEED_BASE + p)
        ctrl = {k: [] for k in ("R_tot", "R_nonray", "rk_tot", "rk_nonray")}
        ctrl_Rray = []
        for ci in range(K_CONTROLS):
            chosen = rng.sample(all_pairs, m)
            cfb = []
            for (x, y) in chosen:
                cfb.append((x, y))
                cfb.append((x, (-y) % p))
            cfb.sort()
            res = analyze_base(cfb, p, r_expected, b, curve_is_origin=False)
            assert res["neg_closed"] and res["M"] == obs["M"]
            assert res["violations"] == 0
            total_violations += res["violations"]
            total_controls += 1
            for k in ctrl:
                ctrl[k].append(res[k])
            ctrl_Rray.append(res["R_ray"])

        # z-scores (sample std over 40 controls)
        stats = {}
        for key, label in (("R_tot", "tot"), ("R_nonray", "non"),
                           ("rk_tot", "rk_tot"), ("rk_nonray", "rk_non")):
            mu, sd = mean_std(ctrl[key])
            z = (obs[key] - mu) / sd if sd > 0 else float("inf")
            stats[label] = {"obs": obs[key], "mu": mu, "sd": sd, "z": z,
                            "min": min(ctrl[key]), "max": max(ctrl[key])}
        z_tot.append(stats["tot"]["z"])
        z_non.append(stats["non"]["z"])
        z_rk_tot.append(stats["rk_tot"]["z"])
        z_rk_non.append(stats["rk_non"]["z"])
        curve_details.append({
            "p": p, "b": b, "r": r_expected, "B": B, "M": obs["M"],
            "m_pairs": obs["m_pairs"],
            "R_tot": obs["R_tot"], "R_ray": obs["R_ray"],
            "R_nonray": obs["R_nonray"],
            "rk_tot": obs["rk_tot"], "rk_nonray": obs["rk_nonray"],
            "ctrl_R_ray_mean": sum(ctrl_Rray) / K_CONTROLS,
            "stats": stats,
        })

    n = len(CURVES)
    sqrtn = math.sqrt(n)
    Z_pool = {
        "R_tot": sum(z_tot) / sqrtn,
        "R_nonray": sum(z_non) / sqrtn,
        "rk_tot": sum(z_rk_tot) / sqrtn,
        "rk_nonray": sum(z_rk_non) / sqrtn,
    }
    max_abs_z_nonray = max(abs(z) for z in z_non)
    verdict = (
        Z_pool["R_tot"] > 3.0
        and max_abs_z_nonray <= 3.0
        and abs(Z_pool["R_nonray"]) <= 2.5
        and Z_pool["rk_tot"] > 2.5
        and abs(Z_pool["rk_nonray"]) <= 2.5
    )
    result = {
        "ok": True,
        "task": "T-10899",
        "K_controls": K_CONTROLS,
        "seed_base": SEED_BASE,
        "total_controls": total_controls,
        "total_violations": total_violations,
        "Z_pool_R_tot": round(Z_pool["R_tot"], 4),
        "max_abs_z_R_nonray": round(max_abs_z_nonray, 4),
        "Z_pool_R_nonray": round(Z_pool["R_nonray"], 4),
        "Z_pool_rk_tot": round(Z_pool["rk_tot"], 4),
        "Z_pool_rk_nonray": round(Z_pool["rk_nonray"], 4),
        "supports_hypothesis": bool(verdict),
        "curves": curve_details,
        "elapsed_s": round(time.time() - t0, 2),
    }
    # pretty print human-readable summary, then final machine line
    print("T-10899 origin-slope factor base census")
    for c in curve_details:
        print(
            "p={p} b={b} r={r} B={B} M={M} R_tot={R_tot} R_ray={R_ray} "
            "R_non={R_nonray} rk_tot={rk_tot} rk_non={rk_nonray}".format(**c)
        )
        for lab in ("tot", "non", "rk_tot", "rk_non"):
            st = c["stats"][lab]
            print("   {lab}: obs={obs} mu={mu:.4f} sd={sd:.4f} z={z:+.4f} range=[{min},{max}]".format(
                lab=lab, **st))
    print("Pooled Z:", {k: round(v, 4) for k, v in Z_pool.items()},
          "max|z_nonray|=", round(max_abs_z_nonray, 4))
    print("thresholds: Z_Rtot>3.0 ->", Z_pool["R_tot"] > 3.0,
          "| max|z_Rnon|<=3.0 ->", max_abs_z_nonray <= 3.0,
          "| |Z_Rnon|<=2.5 ->", abs(Z_pool["R_nonray"]) <= 2.5,
          "| Z_rktot>2.5 ->", Z_pool["rk_tot"] > 2.5,
          "| |Z_rknon|<=2.5 ->", abs(Z_pool["rk_nonray"]) <= 2.5)
    print("VERDICT:", "supports" if verdict else "refutes")
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if verdict else 1


if __name__ == "__main__":
    sys.exit(main())

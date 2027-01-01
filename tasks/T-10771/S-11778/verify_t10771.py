#!/usr/bin/env python3
"""
verify_t10771.py -- Independent exact pure-stdlib census for T-10771.

Tests reciprocal-x factor bases B_p (x sorted by u(x)=x^{-1} mod p)
on six certified prime-order curves E_p: y^2 = x^3 + x + b_p over F_p.

All computations are exact integer/modular arithmetic.  No untrusted code
from other agents is executed.  Scope: synthetic 10-12 bit prime-field curves
for academic ECDLP index-calculus research only.
"""

import json
import math
import random
import statistics
import sys
import time

T0 = time.time()

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
N_CONTROLS = 40
BASE_SEED = 20260000
Z_P_CUT = 3.0
Z_POOL_CUT = 2.5


# ------------------------- basic number theory -------------------------

def is_prime(n):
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
    # Deterministic MR for n < 3.3e24 with these 12 bases.
    for a in small:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def tonelli_shanks(a, p):
    """Return one square root of a mod odd prime p, or None if nonsquare."""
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
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
            if i >= m:
                return None
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


# ------------------------- curve arithmetic (a = 1) -------------------------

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
        lam = ((3 * x1 * x1 + 1) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


# ------------------------- Semaev polynomials -------------------------

def semaev_s3(x1, x2, x3, b, p):
    """Task-stated S_3 for y^2=x^3+x+b."""
    t1 = ((x1 - x2) % p) ** 2 % p
    t1 = t1 * (x3 * x3 % p) % p
    t2 = (2 * (((x1 + x2) % p) * ((x1 * x2 + 1) % p) + 2 * b)) % p
    t2 = t2 * x3 % p
    t3 = ((x1 * x2 % p - 1) % p) ** 2 % p
    t4 = (4 * b * ((x1 + x2) % p)) % p
    return (t1 - t2 + t3 - t4) % p


def tilde_semaev_s3(u1, u2, u3, b, p):
    """Task-stated (u1 u2 u3)^2 * S_3(u1^{-1}, u2^{-1}, u3^{-1})."""
    x1 = pow(u1, p - 2, p)
    x2 = pow(u2, p - 2, p)
    x3 = pow(u3, p - 2, p)
    scale = (u1 * u2 % p) * u3 % p
    scale = scale * scale % p
    return scale * semaev_s3(x1, x2, x3, b, p) % p


# ------------------------- rank over F_r (sparse rows) -------------------------

def rank_mod_r(relations, m, r):
    """Rank over F_r of signed incidence rows (i,j,k,si,sj,sk).

    Rows are sparse dictionaries.  Rank is mathematically <= m-1 because
    every row is orthogonal to the nonzero dlog vector.  Stop once rank
    reaches m-1.
    """
    pivots = {}
    rank = 0
    for (i, j, k, si, sj, sk) in relations:
        row = {}
        for col, val in ((i, si), (j, sj), (k, sk)):
            v = val % r
            if v:
                row[col] = (row.get(col, 0) + v) % r
                if row[col] == 0:
                    del row[col]
        while row:
            c = min(row)
            if c in pivots:
                factor = row[c]
                prow = pivots[c]
                row.pop(c, None)
                for cc, vv in prow:
                    nv = (row.get(cc, 0) - factor * vv) % r
                    if nv:
                        row[cc] = nv
                    else:
                        row.pop(cc, None)
            else:
                inv = pow(row[c], r - 2, r)
                pivots[c] = [
                    (cc, (vv * inv) % r) for cc, vv in row.items() if cc != c
                ]
                rank += 1
                break
        if rank == m - 1:
            break
    return rank


# ------------------------- relation enumeration -------------------------

def analyze_base(points, p, r, b, dlog_map, u_map):
    """Exact relation census + algebraic validation for one factor base.

    points: list of canonical affine points (x, y) with distinct x.
    dlog_map: point -> k in F_r relative to a fixed generator.
    u_map: x -> x^{-1} mod p.
    Returns (R, rank, violations_dict, signs_by_triple).
    """
    m = len(points)
    # signed point lookup: P_k -> (k,+1), -P_k -> (k,-1)
    signed_index = {}
    for k, (x, y) in enumerate(points):
        signed_index[(x, y)] = (k, 1)
        neg = (x, (-y) % p)
        if neg in signed_index:
            raise RuntimeError("P_k equals -P_l in factor base")
        signed_index[neg] = (k, -1)

    relations = []
    seen_triples = set()
    for i in range(m):
        Pi = points[i]
        for j in range(i + 1, m):
            Pj = points[j]
            for sj in (1, -1):
                Q = ec_add(Pi, Pj if sj == 1 else ec_neg(Pj, p), p)
                T = ec_neg(Q, p)
                ent = signed_index.get(T)
                if ent is None:
                    continue
                k, sk = ent
                if k <= j:
                    continue
                triple = (i, j, k)
                if triple in seen_triples:
                    raise RuntimeError("duplicate triple during enumeration")
                seen_triples.add(triple)
                relations.append((i, j, k, 1, sj, sk))

    # independent direct triple-order consistency: sort relations by triple?
    # (i<j<k is already guaranteed by k>j and i<j)
    s3_viol = 0
    ts3_viol = 0
    point_viol = 0
    kernel_viol = 0
    dlog_vec = [dlog_map[pt] for pt in points]
    if any(v == 0 for v in dlog_vec):
        raise RuntimeError("factor-base point is identity")
    for (i, j, k, si, sj, sk) in relations:
        Pi = points[i]
        Pj = points[j] if sj == 1 else ec_neg(points[j], p)
        Pk = points[k] if sk == 1 else ec_neg(points[k], p)
        if ec_add(ec_add(Pi, Pj, p), Pk, p) is not None:
            point_viol += 1
        xi, xj, xk = points[i][0], points[j][0], points[k][0]
        if semaev_s3(xi, xj, xk, b, p) != 0:
            s3_viol += 1
        ui, uj, uk = u_map[xi], u_map[xj], u_map[xk]
        if tilde_semaev_s3(ui, uj, uk, b, p) != 0:
            ts3_viol += 1
        if (si * dlog_vec[i] + sj * dlog_vec[j] + sk * dlog_vec[k]) % r != 0:
            kernel_viol += 1

    R = len(relations)
    rank = rank_mod_r(relations, m, r)
    rank_bound_viol = 0 if rank <= m - 1 else 1
    viol = {
        "S3": s3_viol,
        "tilde_S3": ts3_viol,
        "point_sum": point_viol,
        "kernel": kernel_viol,
        "rank_bound": rank_bound_viol,
        "duplicate": 0,
    }
    return R, rank, viol


def count_s3_zeros_bruteforce(xs, b, p):
    """Independent O(m^3) count of triples with S_3(x_i,x_j,x_k)==0 mod p.

    Uses only the Semaev polynomial (no EC point arithmetic), so it provides
    a fully independent check of the pair-sum relation count R.
    """
    m = len(xs)
    xs = list(xs)
    count = 0
    for i in range(m):
        xi = xs[i]
        for j in range(i + 1, m):
            xj = xs[j]
            dx2 = ((xi - xj) % p) ** 2 % p
            s = (xi + xj) % p
            A = dx2
            B = (2 * (s * ((xi * xj + 1) % p) + 2 * b)) % p
            C = ((xi * xj - 1) % p) ** 2 % p
            C = (C - 4 * b * s) % p
            for k in range(j + 1, m):
                xk = xs[k]
                val = (A * xk % p * xk - B * xk + C) % p
                if val == 0:
                    count += 1
    return count


# ------------------------- curve preparation -------------------------

def prepare_curve(p, b, r_expected):
    a = 1
    if p <= 3 or not is_prime(p):
        raise ValueError("p must be prime > 3")
    disc = (4 * a * a * a + 27 * b * b) % p
    if disc == 0:
        raise ValueError("singular curve")

    # exact point count via Legendre symbol sum
    total = 1
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        total += 1 + legendre(f, p)
    if total != r_expected:
        raise RuntimeError("curve order mismatch: got %d expected %d" % (total, r_expected))
    if not is_prime(r_expected):
        raise RuntimeError("curve order is not prime")

    X_star = []
    canonical = {}
    for x in range(1, p):
        f = (x * x * x + a * x + b) % p
        if f == 0 or legendre(f, p) != 1:
            continue
        y = tonelli_shanks(f, p)
        if y is None or (y * y) % p != f:
            raise RuntimeError("sqrt failed")
        if y > (p - 1) // 2:
            y = p - y
        if not (1 <= y <= (p - 1) // 2):
            raise RuntimeError("canonical y out of range")
        X_star.append(x)
        canonical[x] = y
    X_star.sort()

    # generator G: canonical point with smallest x
    gx = X_star[0]
    G = (gx, canonical[gx])
    dlog_map = {}
    Q = None
    for k in range(r_expected):
        if Q in dlog_map:
            raise RuntimeError("generator order too small")
        dlog_map[Q] = k
        Q = ec_add(Q, G, p)
    if Q is not None or len(dlog_map) != r_expected:
        raise RuntimeError("generator has wrong order")
    # E(F_p) has r points: O + pairs at each valid x; x=0 is excluded from
    # F_p^\\times, so account for its two points when b is a nonzero square.
    x0_points = 2 if (b % p != 0 and legendre(b % p, p) == 1) else 0
    if 1 + 2 * len(X_star) + x0_points != r_expected:
        raise RuntimeError("point-count partition mismatch")

    # verify all X* points are on curve and map exists in dlog table
    for x in X_star:
        P = (x, canonical[x])
        if (P[1] * P[1] - (x * x * x + a * x + b)) % p != 0:
            raise RuntimeError("point not on curve")
        if P not in dlog_map:
            raise RuntimeError("point missing from generator table")

    u_map = {x: pow(x, p - 2, p) for x in X_star}
    return X_star, canonical, dlog_map, u_map


# ------------------------- main -------------------------

def main():
    curve_rows = []
    total_viol = 0
    zR_list = []
    zrank_list = []

    for (p, b, r) in CURVES:
        X_star, canonical, dlog_map, u_map = prepare_curve(p, b, r)
        m = math.isqrt(4 * r)

        # reciprocal-x factor base: first m in ascending u(x)=x^{-1}
        ordered = sorted(X_star, key=lambda x: u_map[x])
        chosen = ordered[:m]
        recip_points = [(x, canonical[x]) for x in chosen]
        R, rank, viol = analyze_base(recip_points, p, r, b, dlog_map, u_map)
        # Independent S3-only triple count on the reciprocal base
        s3_bruteforce = count_s3_zeros_bruteforce(chosen, b, p)
        if s3_bruteforce != R:
            raise RuntimeError("S3 brute-force count %d != pair-sum R %d" % (s3_bruteforce, R))

        # 40 deterministic controls: one random.Random(20260000+p) stream,
        # sample(sorted X_star, m) x 40, sorted by x after sampling.
        rng = random.Random(BASE_SEED + p)
        ctrl_R = []
        ctrl_rank = []
        ctrl_viol = {"S3": 0, "tilde_S3": 0, "point_sum": 0,
                     "kernel": 0, "rank_bound": 0, "duplicate": 0}
        ctrl_s3_checked_ok = True
        # Brute-force S3 count on all controls would be expensive; check all
        # controls with pair-sum, plus brute-force S3 check on first 4 controls
        # per curve as an independent sparse audit.
        for ci in range(N_CONTROLS):
            subset = rng.sample(X_star, m)
            subset.sort()
            pts = [(x, canonical[x]) for x in subset]
            Rc, rc, vc = analyze_base(pts, p, r, b, dlog_map, u_map)
            if ci < 4:
                if count_s3_zeros_bruteforce(subset, b, p) != Rc:
                    ctrl_s3_checked_ok = False
            ctrl_R.append(Rc)
            ctrl_rank.append(rc)
            for key in ctrl_viol:
                ctrl_viol[key] += vc[key]

        if not ctrl_s3_checked_ok:
            raise RuntimeError("control S3 brute-force cross-check failed")

        mu_R = statistics.fmean(ctrl_R)
        sd_R = statistics.stdev(ctrl_R)
        mu_rank = statistics.fmean(ctrl_rank)
        sd_rank = statistics.stdev(ctrl_rank)

        z_R = 0.0 if sd_R == 0.0 and R == mu_R else ((R - mu_R) / sd_R if sd_R > 0 else float("inf"))
        if sd_rank == 0.0:
            z_rank = 0.0 if rank == mu_rank else float("inf")
        else:
            z_rank = (rank - mu_rank) / sd_rank

        zR_list.append(z_R)
        zrank_list.append(z_rank)
        viol_total_curve = sum(viol.values()) + sum(ctrl_viol.values())
        total_viol += viol_total_curve

        row = {
            "p": p,
            "b": b,
            "r": r,
            "m": m,
            "R": R,
            "rank": rank,
            "R_control_mean": mu_R,
            "R_control_sd": sd_R,
            "rank_control_mean": mu_rank,
            "rank_control_sd": sd_rank,
            "z_R": z_R,
            "z_rank": z_rank,
            "recip_violations": viol,
            "control_violations": ctrl_viol,
            "controls": N_CONTROLS,
            "s3_bruteforce_recip": s3_bruteforce,
        }
        curve_rows.append(row)

    Z_pool_R = sum(zR_list) / math.sqrt(len(zR_list))
    Z_pool_rank = sum(zrank_list) / math.sqrt(len(zrank_list))
    max_abs_zR = max(abs(z) for z in zR_list)
    max_abs_zrank = max(abs(z) for z in zrank_list)

    per_curve_ok = all(abs(z) <= Z_P_CUT for z in zR_list) and all(
        abs(z) <= Z_P_CUT for z in zrank_list
    )
    pooled_ok = abs(Z_pool_R) <= Z_POOL_CUT and abs(Z_pool_rank) <= Z_POOL_CUT
    zero_viol_ok = total_viol == 0
    supported = zero_viol_ok and per_curve_ok and pooled_ok
    outcome = "supports" if supported else "refutes"

    result = {
        "ok": True,
        "task": "T-10771",
        "outcome": outcome,
        "total_violations": total_viol,
        "zero_violations": zero_viol_ok,
        "per_curve_thresholds_ok": per_curve_ok,
        "pooled_thresholds_ok": pooled_ok,
        "max_abs_z_R": max_abs_zR,
        "max_abs_z_rank": max_abs_zrank,
        "Z_pool_R": Z_pool_R,
        "Z_pool_rank": Z_pool_rank,
        "curves": curve_rows,
        "controls_per_curve": N_CONTROLS,
        "seed_base": BASE_SEED,
        "elapsed_s": round(time.time() - T0, 3),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    # also write deterministic result file for local inspection (not required)
    try:
        with open("results_t10771.json", "w") as fh:
            json.dump(result, fh, indent=1, sort_keys=True)
    except OSError:
        pass
    # concise human-readable stderr trace
    for row in curve_rows:
        print(
            "p=%d r=%d m=%d R=%d rank=%d zR=%+.6f zrank=%+.6f viol=%d"
            % (
                row["p"], row["r"], row["m"], row["R"], row["rank"],
                row["z_R"], row["z_rank"],
                sum(row["recip_violations"].values()) + sum(row["control_violations"].values()),
            ),
            file=sys.stderr,
        )
    print(
        "Z_pool_R=%+.6f Z_pool_rank=%+.6f max|zR|=%.6f max|zrank|=%.6f total_viol=%d outcome=%s"
        % (Z_pool_R, Z_pool_rank, max_abs_zR, max_abs_zrank, total_viol, outcome),
        file=sys.stderr,
    )


if __name__ == "__main__":
    main()

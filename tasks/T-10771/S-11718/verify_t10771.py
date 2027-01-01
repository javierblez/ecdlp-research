#!/usr/bin/env python3
"""
verify_t10771.py — Pure-stdlib exact census for T-10771.

Scope: ECDLP academic research on synthetic prime-field curves.

Tests whether reciprocal-x factor bases (x sorted by u(x) = x^{-1} mod p)
on six certified prime-order curves
    E_p : y^2 = x^3 + x + b_p,
(p, b_p, r_p) in {(1009, 14, 1013), (1511, 22, 1571), (2003, 20, 2083),
 (2503, 97, 2477), (3001, 31, 3067), (4001, 27, 4019)},
behave statistically like uniformly random size-m factor bases in terms of
Semaev S_3 relation count R and F_r-rank of the signed relation matrix M.

Checks:
  (1) Exact certification |E_p(F_p)| = r_p (prime), using Legendre sums and
      trial-division / deterministic Miller-Rabin primality.
  (2) Zero algebraic violations across the 6 reciprocal-x bases and 40
      uniformly random controls per curve (seed 20260000 + p): every relation
      satisfies S_3(x_i,x_j,x_k) == 0 mod p, the reciprocal form
      tilde_S3(u_i,u_j,u_k) == 0 mod p, and M k == 0 mod r_p, with
      rank_F_r(M) <= m_p - 1.
  (3) Per-curve z-scores |z_p(R)|, |z_p(rank)| <= 3.0 and pooled Stouffer
      |Z_pool(R)|, |Z_pool(rank)| <= 2.5.

Determinism: control PRNG is random.Random(20260000 + p).sample on the
ascending-x sorted list X*(E_p), size m_p = floor(2*sqrt(r_p)) = isqrt(4*r_p).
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


# ---------------------------------------------------------------- arithmetic

def is_prime(n):
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic for n < 3.3e24 with these bases.
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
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


def sqrt_mod(a, p):
    """Tonelli-Shanks square root for odd prime p; returns r with r^2 = a."""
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
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def ec_add(P, Q, a, p):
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
        lam = ((3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def s3_mod(x1, x2, x3, b, p):
    t1 = ((x1 - x2) % p) ** 2 % p * (x3 * x3 % p) % p
    t2 = (2 * (((x1 + x2) % p) * ((x1 * x2 + 1) % p) + 2 * b)) % p
    t2 = t2 * x3 % p
    t3 = ((x1 * x2 % p - 1) % p) ** 2 % p
    t4 = 4 * b * (x1 + x2) % p
    return (t1 - t2 + t3 - t4) % p


def tilde_s3_mod(u1, u2, u3, b, p):
    # tilde_S3(u1,u2,u3) = (u1 u2 u3)^2 * S3(u1^{-1},u2^{-1},u3^{-1})
    x1 = pow(u1, p - 2, p)
    x2 = pow(u2, p - 2, p)
    x3 = pow(u3, p - 2, p)
    scale = (u1 * u2 % p) * u3 % p
    scale = scale * scale % p
    return scale * s3_mod(x1, x2, x3, b, p) % p


# ---------------------------------------------------------------- curve prep

def certify_curve(p, b, r_expected):
    a = 1
    disc = (4 * a * a * a + 27 * b * b) % p
    assert disc != 0, ("singular curve", p, b)
    # point count via Legendre symbols
    cnt = 1  # infinity
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        cnt += 1 + legendre(f, p)
    assert cnt == r_expected, ("order mismatch", p, cnt, r_expected)
    assert is_prime(cnt), ("order not prime", p, cnt)

    X_star = []
    canon_y = {}
    for x in range(1, p):
        f = (x * x * x + a * x + b) % p
        if f == 0:
            continue
        if legendre(f, p) != 1:
            continue
        y = sqrt_mod(f, p)
        if y is None:
            raise RuntimeError("sqrt failed")
        if y > (p - 1) // 2:
            y = p - y
        assert y * y % p == f
        X_star.append(x)
        canon_y[x] = y
    X_star.sort()
    return a, X_star, canon_y


def build_dlog_map(a, b, p, r, X_star):
    """Map every x in X* to dlog of its canonical point P_x wrt generator G.

    Since r is prime, any non-identity point G generates E(F_p). Enumerate
    k = 1..floor((r-1)/2) and assign the canonical point at x(kG) the log
    k or r-k depending on which sign is in [1,(p-1)/2].
    """
    G = None
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if f == 0:
            continue
        if legendre(f, p) == 1:
            y = sqrt_mod(f, p)
            G = (x, y)
            break
    assert G is not None
    assert ec_mul(r, G, a, p) is None

    dlog = {}
    Q = G
    for k in range(1, (r - 1) // 2 + 1):
        xQ, yQ = Q
        canon = yQ if yQ <= (p - 1) // 2 else p - yQ
        # P_{xQ} has canonical y = canon; dlog is k if yQ == canon else -k
        dlog[xQ] = k if yQ == canon else (r - k) % r
        Q = ec_add(Q, G, a, p)
    for x in X_star:
        assert x in dlog, ("missing x in dlog map", x)
    return dlog


# ---------------------------------------------------------------- relations

def enumerate_relations(points, p, a):
    """Return sorted list of relations (triple tuple, sign tuple).

    For each pair i<j compute x(P_i + P_j) and x(P_i - P_j); any matching
    factor-base x_k with k distinct yields a signed relation
    P_i + s2 P_j + s3 P_k = O, normalized so the smallest index has +1.
    """
    m = len(points)
    x_to_idx = {points[i][0]: i for i in range(m)}
    rels = {}  # (i,j,k) sorted -> (ci, cj, ck)
    duplicate_violations = 0
    for i in range(m):
        Pi = points[i]
        xi, yi = Pi
        for j in range(i + 1, m):
            Pj = points[j]
            xj, yj = Pj
            # Sum S = Pi + Pj
            S = ec_add(Pi, Pj, a, p)
            # Difference D = Pi - Pj
            D = ec_add(Pi, (xj, (-yj) % p), a, p)
            for R, sj in ((S, 1), (D, -1)):
                if R is None:
                    continue
                xr, yr = R
                k = x_to_idx.get(xr)
                if k is None or k == i or k == j:
                    continue
                yk = points[k][1]
                if yr == yk:
                    sk = -1
                elif yr == (p - yk) % p:
                    sk = 1
                else:
                    raise RuntimeError("x matched but y mismatch")
                # equation: Pi + sj*Pj + sk*Pk = O
                idx = sorted((i, j, k))
                coeff = {i: 1, j: sj, k: sk}
                a0, b0, c0 = idx
                if a0 == i:
                    signs = (1, coeff[b0], coeff[c0])
                else:
                    # multiply whole equation by coeff[a0] (= k if k<a0? min is k)
                    mult = coeff[a0]
                    signs = (1, mult * coeff[b0], mult * coeff[c0])
                key = (a0, b0, c0)
                prev = rels.get(key)
                if prev is None:
                    rels[key] = signs
                elif prev != signs:
                    duplicate_violations += 1
    return rels, duplicate_violations


def rank_mod_rows(relations, m, r):
    """Incremental sparse Gaussian elimination over F_r.

    Every relation row is orthogonal to the nonzero discrete-log vector, so
    rank <= m-1; stop early when rank reaches m-1.
    """
    pivots = {}
    rank = 0
    max_rank = m - 1
    for key, signs in relations.items():
        row = {}
        for idx, val in zip(key, signs):
            v = val % r
            if v:
                row[idx] = v
        while row:
            c = min(row)
            if c in pivots:
                factor = row[c]
                pr = pivots[c]
                row.pop(c, None)
                for cc, vv in pr.items():
                    if cc == c:
                        continue
                    nv = (row.get(cc, 0) - factor * vv) % r
                    if nv:
                        row[cc] = nv
                    else:
                        row.pop(cc, None)
            else:
                inv = pow(row[c], r - 2, r)
                pivots[c] = {cc: (vv * inv) % r for cc, vv in row.items()}
                rank += 1
                break
        if rank == max_rank:
            return rank
    return rank


def check_base(points, p, a, b, r, dlog, p_u):
    """Compute R, rank, and algebraic violation counts for one factor base."""
    m = len(points)
    rels, dup_viol = enumerate_relations(points, p, a)
    R = len(rels)
    rank = rank_mod_rows(rels, m, r)

    s3_viol = 0
    ts3_viol = 0
    kernel_viol = 0
    dlog_vec = [dlog[points[i][0]] for i in range(m)]
    for (i, j, k), signs in rels.items():
        xi, xj, xk = points[i][0], points[j][0], points[k][0]
        if s3_mod(xi, xj, xk, b, p) != 0:
            s3_viol += 1
        ui = p_u[xi]
        uj = p_u[xj]
        uk = p_u[xk]
        if tilde_s3_mod(ui, uj, uk, b, p) != 0:
            ts3_viol += 1
        s = (signs[0] * dlog_vec[i] + signs[1] * dlog_vec[j] +
             signs[2] * dlog_vec[k]) % r
        if s != 0:
            kernel_viol += 1
    rank_bound_viol = 1 if rank > m - 1 else 0
    return {
        "R": R,
        "rank": rank,
        "s3_violations": s3_viol,
        "tilde_s3_violations": ts3_viol,
        "kernel_violations": kernel_viol,
        "duplicate_violations": dup_viol,
        "rank_bound_violations": rank_bound_viol,
    }


# ---------------------------------------------------------------- main

def main():
    all_violations = 0
    curve_rows = []
    zR_list = []
    zrank_list = []

    for (p, b, r) in CURVES:
        a, X_star, canon_y = certify_curve(p, b, r)
        m = math.isqrt(4 * r)  # floor(2*sqrt(r))
        dlog = build_dlog_map(a, b, p, r, X_star)
        p_u = {x: pow(x, p - 2, p) for x in X_star}

        # Reciprocal-x factor base: sort X* by u(x)=x^{-1} mod p
        ordered = sorted(X_star, key=lambda x: p_u[x])
        chosen = ordered[:m]
        chosen_sorted = sorted(chosen)
        recip_points = [(x, canon_y[x]) for x in chosen_sorted]
        recip_res = check_base(recip_points, p, a, b, r, dlog, p_u)

        # 40 deterministic uniform random controls
        rng = random.Random(BASE_SEED + p)
        ctrl_R = []
        ctrl_rank = []
        ctrl_viol = {"s3": 0, "ts3": 0, "kernel": 0, "dup": 0, "rank_bound": 0}
        for _ in range(N_CONTROLS):
            subset = rng.sample(X_star, m)
            subset.sort()
            pts = [(x, canon_y[x]) for x in subset]
            res = check_base(pts, p, a, b, r, dlog, p_u)
            ctrl_R.append(res["R"])
            ctrl_rank.append(res["rank"])
            ctrl_viol["s3"] += res["s3_violations"]
            ctrl_viol["ts3"] += res["tilde_s3_violations"]
            ctrl_viol["kernel"] += res["kernel_violations"]
            ctrl_viol["dup"] += res["duplicate_violations"]
            ctrl_viol["rank_bound"] += res["rank_bound_violations"]

        mu_R = statistics.mean(ctrl_R)
        sd_R = statistics.stdev(ctrl_R)
        mu_rk = statistics.mean(ctrl_rank)
        sd_rk = statistics.stdev(ctrl_rank)
        zR = (recip_res["R"] - mu_R) / sd_R if sd_R > 0 else 0.0
        zrk = (recip_res["rank"] - mu_rk) / sd_rk if sd_rk > 0 else 0.0
        zR_list.append(zR)
        zrank_list.append(zrk)

        row = {
            "p": p, "b": b, "r": r, "m": m,
            "R": recip_res["R"], "rank": recip_res["rank"],
            "R_mean": mu_R, "R_sd": sd_R,
            "rank_mean": mu_rk, "rank_sd": sd_rk,
            "z_R": zR, "z_rank": zrk,
            "recip_violations": {
                "S3": recip_res["s3_violations"],
                "tilde_S3": recip_res["tilde_s3_violations"],
                "kernel": recip_res["kernel_violations"],
                "duplicate": recip_res["duplicate_violations"],
                "rank_bound": recip_res["rank_bound_violations"],
            },
            "control_violations": {
                "S3": ctrl_viol["s3"],
                "tilde_S3": ctrl_viol["ts3"],
                "kernel": ctrl_viol["kernel"],
                "duplicate": ctrl_viol["dup"],
                "rank_bound": ctrl_viol["rank_bound"],
            },
        }
        curve_rows.append(row)

        v = sum(recip_res[k] for k in (
            "s3_violations", "tilde_s3_violations", "kernel_violations",
            "duplicate_violations", "rank_bound_violations"))
        v += sum(ctrl_viol.values())
        all_violations += v
        sys.stderr.write(
            "p=%d r=%d m=%d R=%d rank=%d zR=%+.4f zrank=%+.4f viol=%d\n" %
            (p, r, m, recip_res["R"], recip_res["rank"], zR, zrk, v))

    Z_pool_R = sum(zR_list) / math.sqrt(len(CURVES))
    Z_pool_rank = sum(zrank_list) / math.sqrt(len(CURVES))
    max_abs_zR = max(abs(z) for z in zR_list)
    max_abs_zrank = max(abs(z) for z in zrank_list)

    clause1 = (all_violations == 0)
    clause2 = (max_abs_zR <= 3.0 and max_abs_zrank <= 3.0)
    clause3 = (abs(Z_pool_R) <= 2.5 and abs(Z_pool_rank) <= 2.5)
    supported = clause1 and clause2 and clause3

    out = {
        "ok": True,
        "task": "T-10771",
        "seed_base": BASE_SEED,
        "controls_per_curve": N_CONTROLS,
        "curves": curve_rows,
        "total_violations": all_violations,
        "max_abs_z_R": max_abs_zR,
        "max_abs_z_rank": max_abs_zrank,
        "Z_pool_R": Z_pool_R,
        "Z_pool_rank": Z_pool_rank,
        "clause1_zero_violations": clause1,
        "clause2_per_curve": clause2,
        "clause3_pooled": clause3,
        "supported": supported,
        "outcome": "supports" if supported else "refutes",
        "elapsed_s": round(time.time() - T0, 2),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

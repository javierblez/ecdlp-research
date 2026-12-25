#!/usr/bin/env python3
"""
T-9453 (D-03): Semaev S_3 factor-base 3-sum relation matrix rank phase transition
and exact 1D kernel dlog recovery on certified prime-order curves E/F_p.

Pure-stdlib, deterministic (SEED=9453), strictly unreduced [r]P = O and
[dlog_i]P_0 = P_i checks, flat timing-free ECDLP_RESULT_JSON on final stdout line.
No o(sqrt(r)) claim: demonstrates the exact Omega(p) relation-enumeration barrier.
"""

import json
import math
import random
import sys
import time

SEED = 9453
PRIMES = [101, 257, 509, 1009]
C_GRID = [1.5, 2.0, 2.5, 3.0]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def precompute_legendre(p: int):
    leg = [-1] * p
    leg[0] = 0
    for x in range(1, (p + 1) // 2):
        leg[(x * x) % p] = 1
    return leg


def count_order(a: int, b: int, p: int, leg) -> int:
    total = 1
    for x in range(p):
        total += 1 + leg[(x * x * x + a * x + b) % p]
    return total


def mod_sqrt(a: int, p: int):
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def j_invariant(a: int, b: int, p: int) -> int:
    d4 = (4 * pow(a, 3, p) + 27 * b * b) % p
    assert d4 != 0
    return (1728 * 4 * pow(a, 3, p) * pow(d4, -1, p)) % p


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Strictly unreduced double-and-add scalar multiplication (never k %= r)."""
    if k == 0 or P is None:
        return None
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def semaev_s3(x1: int, x2: int, x3: int, a: int, b: int, p: int) -> int:
    """
    Exact 3rd Semaev summation polynomial S_3(x1, x2, x3) mod p for y^2 = x^3 + a*x + b:
      (x1 - x2)^2 * x3^2 - 2 * ((x1 + x2)*(x1*x2 + a) + 2*b) * x3
      + (x1*x2 - a)^2 - 4*b*(x1 + x2).
    """
    t1 = ((x1 - x2) * (x1 - x2)) % p
    t2 = (2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) % p
    t3 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    return (t1 * x3 * x3 - t2 * x3 + t3) % p


def enumerate_quotient_points(a: int, b: int, p: int, leg):
    """
    Return all points in E(F_p)/+- sorted by x-coordinate, choosing the canonical
    representative (x, y) with 1 <= y <= (p-1)//2 (valid for odd prime order).
    """
    pts = []
    half = (p - 1) // 2
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if leg[rhs] == 1:
            y = mod_sqrt(rhs, p)
            if y > half:
                y = p - y
            pts.append((x, y))
    return pts


def certify_curves(rng: random.Random):
    """Certify 8 distinct non-anomalous prime-order curves (2 per prime)."""
    curves = []
    for p in PRIMES:
        assert is_prime(p)
        leg = precompute_legendre(p)
        seen_j = set()
        found = 0
        while found < 2:
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * b * b) % p == 0:
                continue
            r = count_order(a, b, p, leg)
            if r == p or not is_prime(r):
                continue
            jv = j_invariant(a, b, p)
            if jv in seen_j:
                continue
            qpts = enumerate_quotient_points(a, b, p, leg)
            assert 2 * len(qpts) + 1 == r
            G = qpts[0]
            if ec_mul_unreduced(r, G, a, p) is not None:
                continue
            if ec_mul_unreduced(r - 1, G, a, p) != ec_neg(G, p):
                continue
            seen_j.add(jv)
            curves.append((p, a, b, r, jv, qpts))
            found += 1
    return curves


def enumerate_3sum_relations(F, a: int, b: int, p: int, r: int):
    """
    Enumerate all distinct 3-sum relations s_i*P_i + s_j*P_j + s_k*P_k = O inside
    factor base F (canonical E/+- representatives). Returns (rows, s3_verified, ec_verified, violations).
    """
    m = len(F)
    x_to_idx = {pt[0]: idx for idx, pt in enumerate(F)}
    seen_rows = set()
    rows = []
    ec_verified = 0
    s3_verified = 0
    violations = 0

    for i in range(m):
        Pi = F[i]
        for j in range(i, m):
            Pj = F[j]
            # Check both P_i + P_j and (if i < j) P_i - P_j
            candidates = [(1, ec_add(Pi, Pj, a, p))]
            if i < j:
                candidates.append((-1, ec_add(Pi, ec_neg(Pj, p), a, p)))
            for sj, S in candidates:
                if S is None:
                    continue
                k = x_to_idx.get(S[0])
                if k is None or k < j:
                    continue
                Pk = F[k]
                # S = P_i + sj*P_j equals either +P_k or -P_k
                if S == Pk:
                    sk = -1  # P_i + sj*P_j - P_k = O
                elif S == ec_neg(Pk, p):
                    sk = 1   # P_i + sj*P_j + P_k = O
                else:
                    violations += 1
                    continue

                # Build canonical sparse row mod r (normalize first nonzero coeff to +1)
                coeffs = {}
                for idx_c, sgn in ((i, 1), (j, sj), (k, sk)):
                    coeffs[idx_c] = (coeffs.get(idx_c, 0) + sgn) % r
                items = [(idx_c, val) for idx_c, val in sorted(coeffs.items()) if val != 0]
                if not items:
                    continue
                inv0 = pow(items[0][1], -1, r)
                norm_row = tuple((idx_c, (val * inv0) % r) for idx_c, val in items)
                if norm_row in seen_rows:
                    continue
                seen_rows.add(norm_row)

                # Dual certification: (1) direct EC sum == O; (2) Semaev S_3(x_i, x_j, x_k) == 0 mod p
                t1 = Pi
                t2 = Pj if sj == 1 else ec_neg(Pj, p)
                t3 = Pk if sk == 1 else ec_neg(Pk, p)
                if ec_add(ec_add(t1, t2, a, p), t3, a, p) is None:
                    ec_verified += 1
                else:
                    violations += 1
                if semaev_s3(Pi[0], Pj[0], Pk[0], a, b, p) == 0:
                    s3_verified += 1
                else:
                    violations += 1
                rows.append(norm_row)

    return rows, ec_verified, s3_verified, violations


def rref_mod_r(rows, num_cols: int, r: int):
    """Exact RREF over F_r. Returns (rank, pivot_cols, mat)."""
    mat = []
    for sparse in rows:
        vec = [0] * num_cols
        for col, val in sparse:
            vec[col] = val % r
        mat.append(vec)

    nrows = len(mat)
    pivot_cols = []
    row_idx = 0
    for col in range(num_cols):
        if row_idx >= nrows:
            break
        piv = None
        for rr in range(row_idx, nrows):
            if mat[rr][col] != 0:
                piv = rr
                break
        if piv is None:
            continue
        mat[row_idx], mat[piv] = mat[piv], mat[row_idx]
        inv_p = pow(mat[row_idx][col], -1, r)
        if inv_p != 1:
            mat[row_idx] = [(v * inv_p) % r for v in mat[row_idx]]
        piv_row = mat[row_idx]
        for rr in range(nrows):
            if rr != row_idx and mat[rr][col] != 0:
                fac = mat[rr][col]
                cur = mat[rr]
                for cc in range(col, num_cols):
                    cur[cc] = (cur[cc] - fac * piv_row[cc]) % r
        pivot_cols.append(col)
        row_idx += 1
    return len(pivot_cols), pivot_cols, mat


def extract_kernel_dlogs(pivot_cols, mat, num_cols: int, r: int):
    """
    Given an RREF matrix of exact rank num_cols - 1 over F_r, extract the unique
    1D kernel vector normalized so dlog[0] == 1 (mod r).
    """
    piv_set = set(pivot_cols)
    free_cols = [c for c in range(num_cols) if c not in piv_set]
    assert len(free_cols) == 1
    fc = free_cols[0]
    vec = [0] * num_cols
    vec[fc] = 1
    for row_i, pc in enumerate(pivot_cols):
        vec[pc] = (-mat[row_i][fc]) % r
    assert vec[0] != 0
    inv0 = pow(vec[0], -1, r)
    return [(v * inv0) % r for v in vec]


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    curves = certify_curves(rng)
    curves_certified = len(curves)
    assert curves_certified == 8

    # Per-c accumulators
    c_stats = {
        c: {
            "cells": 0,
            "full_rank_cells": 0,
            "sum_density": 0.0,
            "sum_rank_ratio": 0.0,
            "total_rels": 0,
            "sum_fb": 0,
        }
        for c in C_GRID
    }

    total_relations = 0
    total_ec_verified = 0
    total_s3_verified = 0
    full_rank_matrices = 0
    kernel_dlogs_total = 0
    kernel_dlogs_verified = 0

    print("=== T-9453: Semaev S_3 3-Sum Relation Matrix Rank Transition & Kernel DLOG Recovery ===")
    for idx, (p, a, b, r, jv, qpts) in enumerate(curves):
        print(f"  Curve {idx+1}: p={p:4d}, y^2=x^3+{a}x+{b}, r={r} (j={jv})")
        for c in C_GRID:
            m = max(6, int(round(c * math.sqrt(p) / 2.0)))
            m = min(m, len(qpts))
            F = qpts[:m]
            rows, ec_v, s3_v, v_rel = enumerate_3sum_relations(F, a, b, p, r)
            violations += v_rel
            total_relations += len(rows)
            total_ec_verified += ec_v
            total_s3_verified += s3_v

            rank, pivot_cols, rref_mat = rref_mod_r(rows, m, r)
            if rank > m - 1:
                # Impossible: true dlog vector always lies in kernel!
                violations += 1

            density = len(rows) / float(m)
            rank_ratio = rank / float(m - 1)
            st = c_stats[c]
            st["cells"] += 1
            st["sum_density"] += density
            st["sum_rank_ratio"] += rank_ratio
            st["total_rels"] += len(rows)
            st["sum_fb"] += m

            dlog_msg = ""
            if rank == m - 1:
                st["full_rank_cells"] += 1
                full_rank_matrices += 1
                dlogs = extract_kernel_dlogs(pivot_cols, rref_mat, m, r)
                P0 = F[0]
                ok_pts = 0
                for ii, Pi in enumerate(F):
                    kernel_dlogs_total += 1
                    rec_pt = ec_mul_unreduced(dlogs[ii], P0, a, p)
                    if rec_pt == Pi:
                        kernel_dlogs_verified += 1
                        ok_pts += 1
                    else:
                        violations += 1
                dlog_msg = f" [FULL RANK -> kernel dlogs {ok_pts}/{m}]"

            print(f"    c={c:.1f}: |F|={m:2d}, rels={len(rows):3d} (rho={density:.3f}), rank={rank:2d}/{m-1:2d} ({rank_ratio:.3f}){dlog_msg}")

    # Monotonicity check: mean rank ratio and full-rank count increase with c
    mean_rr_15 = round(c_stats[1.5]["sum_rank_ratio"] / 8.0, 4)
    mean_rr_20 = round(c_stats[2.0]["sum_rank_ratio"] / 8.0, 4)
    mean_rr_25 = round(c_stats[2.5]["sum_rank_ratio"] / 8.0, 4)
    mean_rr_30 = round(c_stats[3.0]["sum_rank_ratio"] / 8.0, 4)

    mean_rho_15 = round(c_stats[1.5]["sum_density"] / 8.0, 4)
    mean_rho_20 = round(c_stats[2.0]["sum_density"] / 8.0, 4)
    mean_rho_25 = round(c_stats[2.5]["sum_density"] / 8.0, 4)
    mean_rho_30 = round(c_stats[3.0]["sum_density"] / 8.0, 4)

    monotone_rank_transition = (mean_rr_15 < mean_rr_20 < mean_rr_25 <= mean_rr_30)
    if not monotone_rank_transition or full_rank_matrices == 0:
        violations += 1

    print("\n=== Aggregate Rank Phase Transition (8 certified prime-order curves) ===")
    for c in C_GRID:
        st = c_stats[c]
        print(f"  c={c:.1f}: mean_rho={st['sum_density']/8.0:.4f} (theory c^2/6={c*c/6.0:.4f}), "
              f"mean_rank/(|F|-1)={st['sum_rank_ratio']/8.0:.4f}, full_rank={st['full_rank_cells']}/8")
    print(f"Total 3-sum relations: {total_relations} (EC verified: {total_ec_verified}, S_3=0 verified: {total_s3_verified})")
    print(f"Full-rank matrices: {full_rank_matrices}/32, unreduced kernel dlogs verified: {kernel_dlogs_verified}/{kernel_dlogs_total}")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9453",
        "seed": SEED,
        "primes_tested": len(PRIMES),
        "curves_certified": curves_certified,
        "total_cells": curves_certified * len(C_GRID),
        "total_relations": total_relations,
        "total_ec_verified": total_ec_verified,
        "total_s3_verified": total_s3_verified,
        "c15_mean_density": mean_rho_15,
        "c20_mean_density": mean_rho_20,
        "c25_mean_density": mean_rho_25,
        "c30_mean_density": mean_rho_30,
        "c15_mean_rank_ratio": mean_rr_15,
        "c20_mean_rank_ratio": mean_rr_20,
        "c25_mean_rank_ratio": mean_rr_25,
        "c30_mean_rank_ratio": mean_rr_30,
        "c15_full_rank_cells": c_stats[1.5]["full_rank_cells"],
        "c20_full_rank_cells": c_stats[2.0]["full_rank_cells"],
        "c25_full_rank_cells": c_stats[2.5]["full_rank_cells"],
        "c30_full_rank_cells": c_stats[3.0]["full_rank_cells"],
        "full_rank_matrices": full_rank_matrices,
        "kernel_dlogs_total": kernel_dlogs_total,
        "kernel_dlogs_verified": kernel_dlogs_verified,
        "monotone_rank_transition": monotone_rank_transition,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

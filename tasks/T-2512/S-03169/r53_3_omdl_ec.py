#!/usr/bin/env python3
"""
T-2512 (R53.3): Blind real-EC G6 OMDL oracle-elimination + G6-rho calibration on
two certified j=0 pseudo-Mersenne prime-order curves (24-bit and 28-bit) across q in {1, 2, 4}.
Pure Python stdlib; every recovered [n_j]P == Q_j certificate (all q+1 targets/trial) is verified.
"""
import hashlib
import json
import math
import statistics


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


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
        lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, p):
    k = int(k)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def find_j0_pm_curve(bits):
    for c in range(1, 2000):
        p = (1 << bits) - c
        if p % 3 != 1 or not is_prime(p):
            continue
        s3 = tonelli(p - 3, p)
        if s3 is None:
            continue
        if s3 % 2 == 0:
            s3 = p - s3
        r0, r1 = 2 * p, s3
        lim = math.isqrt(4 * p)
        while r1 > lim:
            r0, r1 = r1, r0 % r1
        rem = 4 * p - r1 * r1
        if rem % 3 != 0:
            continue
        y = math.isqrt(rem // 3)
        if 3 * y * y != rem:
            continue
        t = r1
        orders = [
            p + 1 - t, p + 1 + t,
            p + 1 - (t + 3 * y) // 2, p + 1 + (t + 3 * y) // 2,
            p + 1 - (t - 3 * y) // 2, p + 1 + (t - 3 * y) // 2,
        ]
        for r_ord in orders:
            if r_ord % 3 != 1 or not is_prime(r_ord):
                continue
            for b in range(1, 40):
                for x in range(1, 30):
                    yy = tonelli((x * x * x + b) % p, p)
                    if yy is None or yy == 0:
                        continue
                    P = (x, yy)
                    if ec_mul(r_ord, P, p) is None:
                        beta = next(
                            pow(g, (p - 1) // 3, p)
                            for g in range(2, 50)
                            if pow(g, (p - 1) // 3, p) != 1 and pow(pow(g, (p - 1) // 3, p), 3, p) == 1
                        )
                        s3r = tonelli(r_ord - 3, r_ord)
                        lam1 = ((-1 + s3r) * pow(2, -1, r_ord)) % r_ord
                        lam2 = ((-1 - s3r) * pow(2, -1, r_ord)) % r_ord
                        phiP = ((beta * P[0]) % p, P[1])
                        lam = lam1 if ec_mul(lam1, P, p) == phiP else lam2
                        assert ec_mul(lam, P, p) == phiP
                        assert (lam * lam + lam + 1) % r_ord == 0
                        assert abs(p + 1 - r_ord) <= 2 * math.isqrt(p) + 1
                        return {
                            "name": f"j0-PM-{bits}b",
                            "p": p, "c": c, "b": b, "r": r_ord, "r_bits": r_ord.bit_length(),
                            "P": P, "beta": beta, "lam": lam, "certified": True,
                        }
    raise RuntimeError(f"No curve found for {bits} bits")


def gauss_elim_nullspace_1d(A, rhs, r):
    q = len(A)
    m = q + 1
    M = [[A[i][j] % r for j in range(m)] + [rhs[i] % r] for i in range(q)]
    pivots = []
    row = 0
    for col in range(m):
        piv = None
        for i in range(row, q):
            if M[i][col] % r != 0:
                piv = i
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        inv = pow(M[row][col], -1, r)
        M[row] = [(v * inv) % r for v in M[row]]
        for i in range(q):
            if i != row and M[i][col] != 0:
                fac = M[i][col]
                M[i] = [(M[i][j] - fac * M[row][j]) % r for j in range(m + 1)]
        pivots.append(col)
        row += 1
    assert len(pivots) == q
    free_col = next(c for c in range(m) if c not in pivots)
    n0 = [0] * m
    d = [0] * m
    d[free_col] = 1
    for i, pcol in enumerate(pivots):
        n0[pcol] = M[i][m]
        d[pcol] = (-M[i][free_col]) % r
    return n0, d, free_col


def g6_canonical(Pt, p, beta, beta2):
    x, y = Pt
    xs = (x, (x * beta) % p, (x * beta2) % p)
    min_x, k_idx = xs[0], 0
    if xs[1] < min_x:
        min_x, k_idx = xs[1], 1
    if xs[2] < min_x:
        min_x, k_idx = xs[2], 2
    neg_y = (-y) % p
    if y <= neg_y:
        return (min_x, y), (k_idx, 1)
    return (min_x, neg_y), (k_idx, -1)


def blind_g6_dp_rho(p, r, P, Q, beta, lam, seed_tag, db_bits, J=32):
    beta2 = (beta * beta) % p
    lam_pows = (1, lam, (lam * lam) % r)

    def hsc(*args):
        return int.from_bytes(hashlib.sha256(repr((seed_tag,) + args).encode()).digest(), "big") % r

    jumps = []
    for i in range(J):
        ca = 1 + hsc("ja", i) % (r - 1)
        cb = hsc("jb", i)
        jumps.append((ec_add(ec_mul(ca, P, p), ec_mul(cb, Q, p), p), ca, cb))

    j_mask = J - 1
    dp_mask = (1 << db_bits) - 1
    max_trail = 24 * (1 << db_bits)
    dp_table = {}
    total_ops = 0
    trial = 0

    sa_cur = 1 + hsc("sa0") % (r - 1)
    sb_cur = 1 + hsc("sb0") % (r - 1)
    sa_step = 1 + hsc("sastep") % (r - 1)
    sb_step = 1 + hsc("sbstep") % (r - 1)
    S_pt = ec_add(ec_mul(sa_cur, P, p), ec_mul(sb_cur, Q, p), p)
    S_step = ec_add(ec_mul(sa_step, P, p), ec_mul(sb_step, Q, p), p)

    while True:
        trial += 1
        if trial > 1:
            S_pt = ec_add(S_pt, S_step, p)
            sa_cur = (sa_cur + sa_step) % r
            sb_cur = (sb_cur + sb_step) % r
            total_ops += 1
        X, a_cur, b_cur = S_pt, sa_cur, sb_cur
        if X is None:
            continue
        X, (k_idx, sgn) = g6_canonical(X, p, beta, beta2)
        u = (sgn * lam_pows[k_idx]) % r
        a_cur = (a_cur * u) % r
        b_cur = (b_cur * u) % r
        prev_x = None

        for _ in range(max_trail):
            cx = X[0]
            if (cx & dp_mask) == 0:
                prev = dp_table.get(cx)
                if prev is None:
                    dp_table[cx] = (a_cur, b_cur)
                else:
                    a0, b0 = prev
                    db = (b_cur - b0) % r
                    if db != 0:
                        n_rec = ((a0 - a_cur) * pow(db, -1, r)) % r
                        if ec_mul(n_rec, P, p) == Q:
                            return n_rec, total_ops
                break
            idx = cx & j_mask
            jpt, ja, jb = jumps[idx]
            X_next = ec_add(X, jpt, p)
            total_ops += 1
            if X_next is None:
                break
            X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            if prev_x is not None and X_next[0] == prev_x:
                idx = (idx + 1) & j_mask
                jpt, ja, jb = jumps[idx]
                X_next = ec_add(X, jpt, p)
                total_ops += 1
                if X_next is None:
                    break
                X_next, (k_idx, sgn) = g6_canonical(X_next, p, beta, beta2)
            u = (sgn * lam_pows[k_idx]) % r
            prev_x = cx
            X = X_next
            a_cur = ((a_cur + ja) * u) % r
            b_cur = ((b_cur + jb) * u) % r


def run_curve_omdl(curve, n_trials, db_bits):
    p, r, P, beta, lam = curve["p"], curve["r"], curve["P"], curve["beta"], curve["lam"]
    baseline = math.sqrt(math.pi * r / 12.0)
    rows = []
    certs = 0

    for q in (1, 2, 4):
        ops_list = []
        for s in range(1, n_trials + 1):
            # Planted secrets for q+1 targets (solver NEVER sees n_true directly!)
            n_true = [
                1 + (int.from_bytes(hashlib.sha256(f"R53_3:{curve['name']}:q{q}:s{s}:j{j}".encode()).digest(), "big") % (r - 1))
                for j in range(q + 1)
            ]
            Qs = [ec_mul(nj, P, p) for nj in n_true]

            # Adversary chooses full-rank q x (q+1) Vandermonde oracle queries Y_i = sum A[i][j] Q_j
            A = [[pow(i + 1, j, r) for j in range(q + 1)] for i in range(q)]
            # Blind DL oracle answers a_i = log_P(Y_i) = sum A[i][j] n_true[j] mod r
            oracle_ans = [sum(A[i][j] * n_true[j] for j in range(q + 1)) % r for i in range(q)]

            # Gaussian elimination -> 1D affine line n_j = n0_j + s_rem * d_j
            n0, d, j0 = gauss_elim_nullspace_1d(A, oracle_ans, r)
            # Reduced 1D ECDLP instance: Q_rem = Q[j0] - [n0[j0]]P = [s_rem]([d[j0]]P)
            P_rem = ec_mul(d[j0], P, p)
            Q_rem = ec_add(Qs[j0], ec_neg(ec_mul(n0[j0], P, p), p), p)
            s_rec, ops = blind_g6_dp_rho(p, r, P_rem, Q_rem, beta, lam, f"R53_3:rho:{curve['name']}:q{q}:s{s}", db_bits)

            # Reconstruct all q+1 discrete logs and verify EVERY [n_j]P == Q_j
            n_rec = [(n0[j] + s_rec * d[j]) % r for j in range(q + 1)]
            for j in range(q + 1):
                assert n_rec[j] == n_true[j]
                assert ec_mul(n_rec[j], P, p) == Qs[j]
                certs += 1
            ops_list.append(ops)

        mu = statistics.mean(ops_list)
        sd = statistics.stdev(ops_list) if len(ops_list) > 1 else 0.0
        rows.append({
            "curve": curve["name"],
            "q": q,
            "targets_per_trial": q + 1,
            "trials": n_trials,
            "mean_ec_ops": round(mu, 1),
            "sd_ec_ops": round(sd, 1),
            "ratio_to_g6_baseline": round(mu / baseline, 4),
        })
    return rows, certs


def main():
    c24 = find_j0_pm_curve(24)
    c28 = find_j0_pm_curve(28)
    r24, n24 = run_curve_omdl(c24, n_trials=20, db_bits=5)
    r28, n28 = run_curve_omdl(c28, n_trials=6, db_bits=7)
    all_rows = r24 + r28
    ratios = [row["ratio_to_g6_baseline"] for row in all_rows]

    out = {
        "ok": True,
        "curves": [
            {k: c24[k] for k in ("name", "p", "c", "b", "r", "r_bits", "beta", "lam", "certified")},
            {k: c28[k] for k in ("name", "p", "c", "b", "r", "r_bits", "beta", "lam", "certified")},
        ],
        "cell_count": len(all_rows),
        "total_certificates_verified": n24 + n28,
        "min_ratio_to_g6_baseline": min(ratios),
        "max_ratio_to_g6_baseline": max(ratios),
        "no_sub_sqrt_claim": True,
        "cells": all_rows,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11276.

Orthogonal modular lattice shortest-vector lengths for doubling-orbit
x-coordinates on three certified prime-order curves E1/F_10007,
E2/F_20011, E3/F_30011, dimensions d in {3,4,5}.

For each curve, first N=200 scalars k>=1 with x([k]P) != 0 mod p define
doubling-orbit vectors v_k=(x([k]P), x([2k]P), ..., x([2^{d-1}k]P)).
For each vector v with v1 !=0, construct the orthogonal lattice basis of
Lambda_p^perp(v):
  row 1 = (p,0,...,0)
  row i>=2 = (-v_i*v1^{-1} mod p, 0,...,1,...,0) (1 in coordinate i)
with exact determinant p.  Apply exact rational LLL (delta=3/4), verify
size reduction, Lovasz condition, determinant, and vector orthogonality
mod p; compute gamma1 = ||b1||_2 / p^(1/d).

Compare 200 structured vectors per cell against 200 matched deterministic
SHA-256 rejection-sampled uniform controls w in {1..p-1} x {0..p-1}^{d-1}.
Report per-cell sample means/stds/minima, Welch two-sample z-scores (9
cells), and pooled Stouffer Z; classify under max|z|<3.0 and |Z|<2.5.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import hashlib
import json
import math
import statistics
from fractions import Fraction

SEED = 112760
N = 200
DIMS = (3, 4, 5)
CURVES = [
    (1, 10007, 1, 28, 9851, (2, 4582)),
    (2, 20011, 1, 36, 19927, (1, 5325)),
    (3, 30011, 1, 15, 29833, (2, 5)),
]
DELTA = Fraction(3, 4)


def is_prime(n):
    if n < 2:
        return False
    if n == 2:
        return True
    if n % 2 == 0:
        return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
            continue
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


def inv(a, p):
    return pow(a % p, p - 2, p)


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
        lam = (3 * x1 * x1 + a) % p * inv(2 * y1, p) % p
    else:
        lam = (y2 - y1) % p * inv(x2 - x1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def gso(B):
    n = len(B)
    Bstar = [[Fraction(x) for x in row] for row in B]
    mu = [[Fraction(0)] * n for _ in range(n)]
    norm = [Fraction(0)] * n
    for i in range(n):
        v = Bstar[i]
        for j in range(i):
            if norm[j] != 0:
                m = sum(Bstar[i][k] * Bstar[j][k]
                        for k in range(n)) / norm[j]
            else:
                m = Fraction(0)
            mu[i][j] = m
            if m != 0:
                for k in range(n):
                    v[k] -= m * Bstar[j][k]
        norm[i] = sum(x * x for x in v)
    return mu, norm


def round_nearest(q):
    fl = q.numerator // q.denominator
    return fl + 1 if q - fl > Fraction(1, 2) else fl


def lll_exact(B):
    B = [row[:] for row in B]
    n = len(B)
    mu, norm = gso(B)
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round_nearest(mu[k][j])
            if q:
                B[k] = [B[k][t] - q * B[j][t] for t in range(n)]
                for i in range(j):
                    mu[k][i] -= q * mu[j][i]
                mu[k][j] -= q
        if norm[k] >= (DELTA - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            for j in range(k - 1):
                mu[k][j], mu[k - 1][j] = mu[k - 1][j], mu[k][j]
            m = mu[k][k - 1]
            Bnew = norm[k] + m * m * norm[k - 1]
            mu[k][k - 1] = m * norm[k - 1] / Bnew
            norm[k] = norm[k - 1] * norm[k] / Bnew
            norm[k - 1] = Bnew
            for i in range(k + 1, n):
                t = mu[i][k]
                mu[i][k] = mu[i][k - 1] - m * t
                mu[i][k - 1] = t + mu[k][k - 1] * mu[i][k]
            if k > 1:
                k -= 1
    return B


def det_bareiss(M):
    A = [row[:] for row in M]
    n = len(A)
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = None
            for i in range(k + 1, n):
                if A[i][k] != 0:
                    sw = i
                    break
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        pivot = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * pivot - A[i][k] * A[k][j]) // prev
        prev = pivot
        for i in range(k + 1, n):
            A[i][k] = 0
    return sign * A[n - 1][n - 1]


def basis_for(v, p):
    d = len(v)
    v1inv = inv(v[0], p)
    B = [[p] + [0] * (d - 1)]
    for i in range(1, d):
        row = [0] * d
        row[0] = (-v[i] * v1inv) % p
        row[i] = 1
        B.append(row)
    return B


def verify_reduced(B, p, v):
    d = len(B)
    mu, norm = gso(B)
    size_ok = all(abs(mu[i][j]) <= Fraction(1, 2)
                  for i in range(d) for j in range(i))
    lovasz_ok = all(
        norm[k] >= (DELTA - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]
        for k in range(1, d))
    det_ok = abs(det_bareiss(B)) == p
    orth_ok = all(sum(row[i] * v[i] for i in range(d)) % p == 0
                  for row in B)
    return size_ok, lovasz_ok, det_ok, orth_ok


def gamma1(B, p):
    d = len(B)
    n2 = sum(x * x for x in B[0])
    return math.sqrt(n2) / (p ** (1.0 / d))


def sha_controls(idx, d, p, m):
    seed = f"T-11276|curve={idx}|d={d}|p={p}|trial={m}|control".encode()
    # First coordinate uniform on {1,..,p-1}, remaining on {0,..,p-1}.
    limit1 = ((1 << 32) // (p - 1)) * (p - 1)
    limitp = ((1 << 32) // p) * p
    out = []
    ctr = 0
    hashes = 0
    while len(out) < d:
        dig = hashlib.sha256(seed + b"|ctr=" + str(ctr).encode()).digest()
        ctr += 1
        hashes += 1
        for off in (0, 4, 8, 12, 16, 20, 24, 28):
            if len(out) == d:
                break
            val = int.from_bytes(dig[off:off + 4], "big")
            if len(out) == 0:
                if val < limit1:
                    out.append(1 + val % (p - 1))
            else:
                if val < limitp:
                    out.append(val % p)
    return out, hashes


def main():
    out = {
        "task": "T-11276",
        "seed": SEED,
        "paired_trials_per_cell": N,
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "cells_tested": 0,
        "bases_lll_checked": 0,
        "lll_size_violations": 0,
        "lll_lovasz_violations": 0,
        "lll_determinant_violations": 0,
        "orthogonality_vector_checks": 0,
        "orthogonality_violations": 0,
        "control_sha256_hashes": 0,
        "max_abs_welch_z": 0.0,
        "stouffer_Z": 0.0,
        "threshold_max_abs_z": 3.0,
        "threshold_abs_pooled_Z": 2.5,
        "all_cells_within_threshold": True,
        "pooled_within_threshold": True,
        "hypothesis_supported": False,
        "violations": 0,
    }
    zvals = []
    for (idx, p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        exact_count = point_count(p, a, b)
        P_on = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        rP = ec_mul(r, P, a, p)
        cert = (is_prime(p) and is_prime(r) and p > 3 and r != p
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and P_on and exact_count == r and rP is None)
        out[f"{pref}_certified"] = bool(cert)
        out[f"{pref}_r"] = r
        out[f"{pref}_exact_point_count"] = exact_count
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        # Collect first N scalars k with x([k]P)!=0 and their doubling orbits.
        orbit_x = []
        cur = None
        k = 0
        while len(orbit_x) < N:
            k += 1
            cur = ec_add(cur, P, a, p)
            if cur is not None and cur[0] % p != 0:
                row = [cur[0]]
                Q = cur
                for _ in range(max(DIMS) - 1):
                    Q = ec_add(Q, Q, a, p)
                    row.append(Q[0] % p)
                orbit_x.append(row)
        for d in DIMS:
            cell = f"{pref}_d{d}"
            out["cells_tested"] += 1
            gs = []
            gc = []
            for m in range(N):
                v = orbit_x[m][:d]
                B = basis_for(v, p)
                BR = lll_exact(B)
                so, lo, do, oo = verify_reduced(BR, p, v)
                out["bases_lll_checked"] += 1
                out["orthogonality_vector_checks"] += d
                if not so:
                    out["lll_size_violations"] += 1
                    out["violations"] += 1
                if not lo:
                    out["lll_lovasz_violations"] += 1
                    out["violations"] += 1
                if not do:
                    out["lll_determinant_violations"] += 1
                    out["violations"] += 1
                if not oo:
                    out["orthogonality_violations"] += 1
                    out["violations"] += 1
                gs.append(gamma1(BR, p))
                # paired SHA-256 control vector
                w, nh = sha_controls(idx, d, p, m)
                out["control_sha256_hashes"] += nh
                Bc = basis_for(w, p)
                BRc = lll_exact(Bc)
                soc, loc, doc, ooc = verify_reduced(BRc, p, w)
                out["bases_lll_checked"] += 1
                out["orthogonality_vector_checks"] += d
                if not soc:
                    out["lll_size_violations"] += 1
                    out["violations"] += 1
                if not loc:
                    out["lll_lovasz_violations"] += 1
                    out["violations"] += 1
                if not doc:
                    out["lll_determinant_violations"] += 1
                    out["violations"] += 1
                if not ooc:
                    out["orthogonality_violations"] += 1
                    out["violations"] += 1
                gc.append(gamma1(BRc, p))
            ms = statistics.mean(gs)
            ss = statistics.stdev(gs)
            mc = statistics.mean(gc)
            sc = statistics.stdev(gc)
            denom = math.sqrt(ss * ss / N + sc * sc / N)
            z = (ms - mc) / denom if denom > 0 else 0.0
            zvals.append(z)
            out[f"{cell}_struct_mean"] = round(ms, 6)
            out[f"{cell}_struct_std"] = round(ss, 6)
            out[f"{cell}_struct_min"] = round(min(gs), 6)
            out[f"{cell}_ctrl_mean"] = round(mc, 6)
            out[f"{cell}_ctrl_std"] = round(sc, 6)
            out[f"{cell}_ctrl_min"] = round(min(gc), 6)
            out[f"{cell}_welch_z"] = round(z, 6)
    out["max_abs_welch_z"] = round(max(abs(z) for z in zvals), 6)
    out["stouffer_Z"] = round(sum(zvals) / math.sqrt(len(zvals)), 6)
    out["all_cells_within_threshold"] = bool(
        all(abs(z) < 3.0 for z in zvals))
    out["pooled_within_threshold"] = bool(abs(out["stouffer_Z"]) < 2.5)
    out["hypothesis_supported"] = bool(
        out["all_cells_within_threshold"]
        and out["pooled_within_threshold"])
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["cells_tested"] == 9
        and out["bases_lll_checked"] == 3600
        and out["lll_size_violations"] == 0
        and out["lll_lovasz_violations"] == 0
        and out["lll_determinant_violations"] == 0
        and out["orthogonality_violations"] == 0
        and len(zvals) == 9)
    print("T-11276 orthogonal modular lattice shortest-vector verifier")
    for (idx, p, a, b, r, P) in CURVES:
        for d in DIMS:
            cell = f"p{p}_d{d}"
            print(f"{cell}: struct {out[cell+'_struct_mean']:.4f} +/- "
                  f"{out[cell+'_struct_std']:.4f} min {out[cell+'_struct_min']:.4f}; "
                  f"ctrl {out[cell+'_ctrl_mean']:.4f} +/- "
                  f"{out[cell+'_ctrl_std']:.4f} min {out[cell+'_ctrl_min']:.4f}; "
                  f"z={out[cell+'_welch_z']:+.4f}")
    print(f"bases={out['bases_lll_checked']} orth_vectors="
          f"{out['orthogonality_vector_checks']} "
          f"max|z|={out['max_abs_welch_z']:.4f} "
          f"Z={out['stouffer_Z']:+.4f} "
          f"supported={out['hypothesis_supported']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""T-11245: Simultaneous Diophantine approximation pseudorandomness of
elliptic-curve addition chord slopes on prime-order curves.

Pure stdlib deterministic verifier (<90 s target):

  * certifies four explicit short-Weierstrass prime-order curves by exact
    Legendre point counts, primality, discriminant, [r]P=O, and chord-slope
    recurrence;
  * forms the (d+1)-dimensional Lagarias lattice for d in {3,4,5} from
    N=200 disjoint windows of chord slopes and M=200 matched SHA-256
    rejection-sampled uniform controls per cell (12 cells, 4800 lattices);
  * runs exact rational LLL with delta=3/4, verifying size reduction,
    Lovasz condition, and exact unimodular determinant |det|=p^d for every
    reduced basis;
  * reports per-cell mean/std of gamma = ||b1|| / p^(d/(d+1)) and
    ln(orthogonality defect), and Welch two-sample z-scores (24 statistics)
    for structured vs control, with outcome supports/refutes using
    |z|<3.5 and gamma>=0.5 thresholds.

NOTE on slope convention: the recurrence stated in the task,
x((k+1)P) = lambda_k^2 - x(kP) - x(P) mod p, is satisfied by the
addition-step chord slopes lambda_1 = tangent slope at P and, for k>=2,
lambda_k = slope of the line through kP and P.  The literal slope through
kP and (k+1)P does not satisfy that recurrence (e.g. on E1 k=2 gives
x(3P) mismatch); this verifier uses the unique slopes satisfying the
stated recurrence and documents the discrepancy.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import hashlib
import json
import math
import statistics
from fractions import Fraction

CURVES = [
    # index, p, a, b, r, P
    (1, 12007, 1, 28, 12043, (1, 1373)),
    (2, 16001, 1, 26, 15859, (2, 6)),
    (3, 22003, 0, 7, 21739, (2, 2401)),
    (4, 28001, 1, 9, 28069, (6, 9414)),
]
D_VALUES = (3, 4, 5)
N_WINDOWS = 200
M_CONTROLS = 200
SEED_BASE = 112450
DELTA = Fraction(3, 4)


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
    rem = q - fl
    return fl + 1 if rem > Fraction(1, 2) else fl


def lll_exact(B):
    """Exact rational LLL (delta=3/4), row basis; incremental updates."""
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


def verify_lll(B, p, d):
    n = d + 1
    mu, norm = gso(B)
    size_ok = all(abs(mu[i][j]) <= Fraction(1, 2)
                  for i in range(n) for j in range(i))
    lovasz_ok = all(
        norm[k] >= (DELTA - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]
        for k in range(1, n))
    det_ok = abs(det_bareiss(B)) == p ** d
    return size_ok, lovasz_ok, det_ok


def basis_for_vector(v, p):
    d = len(v)
    B = [[1] + [x % p for x in v]]
    for j in range(1, d + 1):
        row = [0] * (d + 1)
        row[j] = p
        B.append(row)
    return B


def metrics(B, p, d):
    n = d + 1
    n2 = [sum(x * x for x in row) for row in B]
    gamma = math.sqrt(n2[0]) / (p ** (d / n))
    ln_delta = 0.5 * sum(math.log(x) for x in n2) - d * math.log(p)
    return gamma, ln_delta, n2


def sha_control_vector(curve_idx, d, p, m):
    seed = f"T-11245|curve={curve_idx}|d={d}|p={p}|control={m}".encode()
    limit = ((1 << 32) // p) * p
    coords = []
    ctr = 0
    hashes = 0
    while len(coords) < d:
        dig = hashlib.sha256(seed + b"|ctr=" + str(ctr).encode()).digest()
        ctr += 1
        hashes += 1
        for off in (0, 4, 8, 12, 16, 20, 24, 28):
            if len(coords) == d:
                break
            val = int.from_bytes(dig[off:off + 4], "big")
            if val < limit:
                coords.append(val % p)
    return coords, hashes


def welch_z(a, b):
    na, nb = len(a), len(b)
    ma, mb = statistics.mean(a), statistics.mean(b)
    va, vb = statistics.variance(a), statistics.variance(b)
    den = math.sqrt(va / na + vb / nb)
    return (ma - mb) / den if den > 0 else 0.0


def main():
    out = {
        "task": "T-11245",
        "seed_base": SEED_BASE,
        "curves_tested": len(CURVES),
        "curves_certified": 0,
        "all_curves_certified": True,
        "d_values": "3,4,5",
        "windows_per_cell": N_WINDOWS,
        "controls_per_cell": M_CONTROLS,
        "cells_tested": 0,
        "lattices_lll_total": 0,
        "lll_size_reduction_violations": 0,
        "lll_lovasz_violations": 0,
        "lll_determinant_violations": 0,
        "chord_slope_recurrence_checks": 0,
        "chord_slope_recurrence_violations": 0,
        "control_sha256_hashes": 0,
        "z_statistics_count": 0,
        "z_statistics_abs_ge_3_5": 0,
        "gamma_cells_ge_0_5": 0,
        "max_abs_welch_z": 0.0,
        "min_gamma_struct_mean": 0.0,
        "literal_consecutive_slope_note": "literal kP->(k+1)P chord slope does not satisfy stated recurrence; addition-step chord slope through kP and P used",
        "hypothesis_supported": False,
        "violations": 0,
    }
    z_values = []
    gamma_means = []
    for (ci, p, a, b, r, P) in CURVES:
        pref = f"p{p}"
        exact_count = point_count(p, a, b)
        disc_ok = (4 * a ** 3 + 27 * b * b) % p != 0
        p_prime = is_prime(p)
        r_prime = is_prime(r)
        P_on = (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        rP = ec_mul(r, P, a, p)
        cert = (p_prime and r_prime and r != p and r > 3 and disc_ok and
                P_on and exact_count == r and rP is None)
        out[f"{pref}_certified"] = bool(cert)
        out[f"{pref}_exact_point_count"] = exact_count
        out[f"{pref}_r"] = r
        if cert:
            out["curves_certified"] += 1
        else:
            out["all_curves_certified"] = False
            out["violations"] += 1
        # Points kP up to maximum index needed for d=5 windows.
        max_k = 1 + (N_WINDOWS - 1) * max(D_VALUES) + max(D_VALUES)
        # Need slope lambda_k for k up to 1+(N-1)*d+d-1 = max_k-1;
        # requires point x((k+1)P) up to max_k.
        pts = [None, P]
        for _ in range(2, max_k + 1):
            pts.append(ec_add(pts[-1], P, a, p))
        lambdas = {}
        for k in range(1, max_k):
            Qk = pts[k]
            Qk1 = pts[k + 1]
            if k == 1:
                lam = ((3 * Qk[0] * Qk[0] + a) % p) * inv(2 * Qk[1], p) % p
            else:
                denom = (Qk[0] - P[0]) % p
                if denom == 0:
                    out["chord_slope_recurrence_violations"] += 1
                    lam = 0
                else:
                    lam = (Qk[1] - P[1]) % p * inv(denom, p) % p
            lambdas[k] = lam
            out["chord_slope_recurrence_checks"] += 1
            if (lam * lam - Qk[0] - P[0]) % p != Qk1[0]:
                out["chord_slope_recurrence_violations"] += 1
        for d in D_VALUES:
            cell_tag = f"p{p}_d{d}"
            out["cells_tested"] += 1
            gamma_s = []
            lnd_s = []
            gamma_c = []
            lnd_c = []
            # Structured windows.
            for m in range(N_WINDOWS):
                start = 1 + m * d
                v = [lambdas[start + t] for t in range(d)]
                B = basis_for_vector(v, p)
                BR = lll_exact(B)
                so, lo, do = verify_lll(BR, p, d)
                out["lattices_lll_total"] += 1
                if not so:
                    out["lll_size_reduction_violations"] += 1
                    out["violations"] += 1
                if not lo:
                    out["lll_lovasz_violations"] += 1
                    out["violations"] += 1
                if not do:
                    out["lll_determinant_violations"] += 1
                    out["violations"] += 1
                g, ld, _ = metrics(BR, p, d)
                gamma_s.append(g)
                lnd_s.append(ld)
            # Deterministic SHA-256 rejection controls.
            for m in range(M_CONTROLS):
                v, nh = sha_control_vector(ci, d, p, m)
                out["control_sha256_hashes"] += nh
                B = basis_for_vector(v, p)
                BR = lll_exact(B)
                so, lo, do = verify_lll(BR, p, d)
                out["lattices_lll_total"] += 1
                if not so:
                    out["lll_size_reduction_violations"] += 1
                    out["violations"] += 1
                if not lo:
                    out["lll_lovasz_violations"] += 1
                    out["violations"] += 1
                if not do:
                    out["lll_determinant_violations"] += 1
                    out["violations"] += 1
                g, ld, _ = metrics(BR, p, d)
                gamma_c.append(g)
                lnd_c.append(ld)
            gs_m, gs_s = statistics.mean(gamma_s), statistics.stdev(gamma_s)
            gc_m, gc_s = statistics.mean(gamma_c), statistics.stdev(gamma_c)
            ls_m, ls_s = statistics.mean(lnd_s), statistics.stdev(lnd_s)
            lc_m, lc_s = statistics.mean(lnd_c), statistics.stdev(lnd_c)
            z_g = welch_z(gamma_s, gamma_c)
            z_l = welch_z(lnd_s, lnd_c)
            z_values.extend([z_g, z_l])
            gamma_means.append(gs_m)
            out[f"{cell_tag}_gamma_struct_mean"] = round(gs_m, 6)
            out[f"{cell_tag}_gamma_struct_std"] = round(gs_s, 6)
            out[f"{cell_tag}_gamma_ctrl_mean"] = round(gc_m, 6)
            out[f"{cell_tag}_gamma_ctrl_std"] = round(gc_s, 6)
            out[f"{cell_tag}_z_gamma"] = round(z_g, 6)
            out[f"{cell_tag}_lndelta_struct_mean"] = round(ls_m, 6)
            out[f"{cell_tag}_lndelta_struct_std"] = round(ls_s, 6)
            out[f"{cell_tag}_lndelta_ctrl_mean"] = round(lc_m, 6)
            out[f"{cell_tag}_lndelta_ctrl_std"] = round(lc_s, 6)
            out[f"{cell_tag}_z_lndelta"] = round(z_l, 6)
    out["z_statistics_count"] = len(z_values)
    out["z_statistics_abs_ge_3_5"] = sum(1 for z in z_values if abs(z) >= 3.5)
    out["max_abs_welch_z"] = round(max(abs(z) for z in z_values), 6)
    out["gamma_cells_ge_0_5"] = sum(1 for g in gamma_means if g >= 0.5)
    out["min_gamma_struct_mean"] = round(min(gamma_means), 6)
    out["violations"] += out["chord_slope_recurrence_violations"]
    out["violations"] += out["z_statistics_abs_ge_3_5"]
    out["violations"] += (len(CURVES) * len(D_VALUES) -
                          out["gamma_cells_ge_0_5"])
    out["hypothesis_supported"] = bool(
        out["all_curves_certified"]
        and out["chord_slope_recurrence_violations"] == 0
        and out["z_statistics_abs_ge_3_5"] == 0
        and out["gamma_cells_ge_0_5"] == len(CURVES) * len(D_VALUES)
        and out["lll_size_reduction_violations"] == 0
        and out["lll_lovasz_violations"] == 0
        and out["lll_determinant_violations"] == 0)
    out["ok"] = bool(
        out["violations"] == 0
        and out["all_curves_certified"]
        and out["curves_certified"] == len(CURVES)
        and out["cells_tested"] == 12
        and out["lattices_lll_total"] == 4800
        and out["z_statistics_count"] == 24)
    print("T-11245 chord-slope Lagarias lattice rational-LLL verifier")
    print(f"curves={out['curves_certified']}/{len(CURVES)} "
          f"cells={out['cells_tested']} lattices={out['lattices_lll_total']} "
          f"recurrence_checks={out['chord_slope_recurrence_checks']} "
          f"max_abs_z={out['max_abs_welch_z']} "
          f"min_gamma={out['min_gamma_struct_mean']} "
          f"supported={out['hypothesis_supported']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

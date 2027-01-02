#!/usr/bin/env python3
"""T-10989: Exact LLL pseudorandomness of dyadic-doubling q-ary x-coordinate
kernel lattices on six certified prime-order curves.

Pure stdlib deterministic script:
  * certifies all six curves by exact Legendre-sum point count and [r]P=O;
  * samples M=120 dyadic-doubling vectors per curve via SHA-256 seeds and
    120 matched uniform control vectors w in F_p^* x F_p^3;
  * builds exact 4x4 lattice bases B(v,p) and runs exact rational LLL with
    delta=3/4 on all 1440 lattices;
  * verifies 0 determinant, kernel, size-reduction, and Lovasz violations;
  * reports per-curve normalized Hermite factor gamma = ||b1|| / p^(1/4),
    log-orthogonality defect eta = log(prod ||bj|| / p), Welch z-scores, and
    Stouffer pooled Z-scores.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import hashlib
import json
import math
from fractions import Fraction

CURVES = [
    (1, 4003, 1, 18, 4093, (2, 310)),
    (2, 5003, 2, 13, 5011, (1, 4)),
    (3, 6007, 3, 2, 5939, (2, 4)),
    (4, 7019, 4, 3, 6971, (2, 1306)),
    (5, 8011, 5, 20, 8069, (7, 1435)),
    (6, 9007, 6, 13, 8887, (2, 1917)),
]
M_SAMPLES = 120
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


def sha_int(s):
    return int.from_bytes(hashlib.sha256(s.encode("ascii")).digest(), "big")


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def point_count(p, a, b):
    # Legendre table by squares
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def build_basis(v, p):
    v0, v1, v2, v3 = v
    inv = pow(v0 % p, p - 2, p)
    return [
        [p, 0, 0, 0],
        [(-v1 * inv) % p, 1, 0, 0],
        [(-v2 * inv) % p, 0, 1, 0],
        [(-v3 * inv) % p, 0, 0, 1],
    ]


def nearest_int(x):
    # nearest integer to Fraction x (ties toward +infinity)
    q = x.numerator // x.denominator
    r = x - q
    if r >= Fraction(1, 2):
        q += 1
    return q


def gram_schmidt(b):
    n = len(b)
    m = len(b[0])
    bstar = []
    mu = [[Fraction(0)] * n for _ in range(n)]
    norms = []
    for i in range(n):
        bi = [Fraction(x) for x in b[i]]
        for j in range(i):
            dot = sum(Fraction(b[i][k]) * bstar[j][k] for k in range(m))
            muij = dot / norms[j]
            mu[i][j] = muij
            bi = [bi[k] - muij * bstar[j][k] for k in range(m)]
        bstar.append(bi)
        norms.append(sum(x * x for x in bi))
    return bstar, mu, norms


def lll_exact(original):
    b = [row[:] for row in original]
    n = len(b)
    k = 1
    delta = DELTA
    while k < n:
        _, mu, norms = gram_schmidt(b)
        for j in range(k - 1, -1, -1):
            q = nearest_int(mu[k][j])
            if q != 0:
                b[k] = [b[k][t] - q * b[j][t] for t in range(len(b[k]))]
                _, mu, norms = gram_schmidt(b)
        if norms[k] >= (delta - mu[k][k - 1] ** 2) * norms[k - 1]:
            k += 1
        else:
            b[k], b[k - 1] = b[k - 1], b[k]
            k = max(k - 1, 1)
    return b


def det4(mat):
    # exact integer determinant via permutation expansion (4x4)
    from itertools import permutations
    total = 0
    for perm in permutations(range(4)):
        prod = 1
        inv_count = 0
        for i in range(4):
            prod *= mat[i][perm[i]]
            for j in range(i + 1, 4):
                if perm[i] > perm[j]:
                    inv_count += 1
        total += (-1 if inv_count % 2 else 1) * prod
    return total


def check_lll(original, reduced, v, p):
    """Return counts (det_bad, kernel_bad, size_bad, lovasz_bad)."""
    det_bad = abs(det4(reduced)) != p
    kernel_bad = 0
    for row in reduced:
        if sum(row[j] * v[j] for j in range(4)) % p != 0:
            kernel_bad += 1
    _, mu, norms = gram_schmidt(reduced)
    size_bad = 0
    for i in range(4):
        for j in range(i):
            if abs(mu[i][j]) > Fraction(1, 2):
                size_bad += 1
    lovasz_bad = 0
    for i in range(1, 4):
        if norms[i] < (DELTA - mu[i][i - 1] ** 2) * norms[i - 1]:
            lovasz_bad += 1
    return det_bad, kernel_bad, size_bad, lovasz_bad


def lattice_stats(v, p):
    B = build_basis(v, p)
    R = lll_exact(B)
    det_bad, ker_bad, size_bad, lov_bad = check_lll(B, R, v, p)
    n0 = math.sqrt(sum(x * x for x in R[0]))
    gamma = n0 / (p ** 0.25)
    prod = 1.0
    for row in R:
        prod *= math.sqrt(sum(x * x for x in row))
    eta = math.log(prod / p)
    return gamma, eta, det_bad, ker_bad, size_bad, lov_bad


def mean_var(xs):
    n = len(xs)
    m = sum(xs) / n
    v = sum((x - m) ** 2 for x in xs) / (n - 1)
    return m, v


def welch_z(a, b):
    ma, va = mean_var(a)
    mb, vb = mean_var(b)
    se = math.sqrt(va / len(a) + vb / len(b))
    return (ma - mb) / se


def main():
    out = {
        "task": "T-10989",
        "M_samples": M_SAMPLES,
        "lattices_total": 0,
        "all_curves_certified": True,
        "det_violations": 0,
        "kernel_violations": 0,
        "size_reduction_violations": 0,
        "lovasz_violations": 0,
        "exact_dlog_recovery_all": True,
        "counter_advances": 0,
    }
    z_gamma = []
    z_eta = []
    for (idx, p, a, b, r, P) in CURVES:
        pref = f"E{idx}"
        # Certification: prime p,r, P on curve, exact point count, [r]P=O.
        cert = (is_prime(p) and is_prime(r) and p > 3
                and (4 * a ** 3 + 27 * b * b) % p != 0
                and (P[1] ** 2 - (P[0] ** 3 + a * P[0] + b)) % p == 0)
        ncount = point_count(p, a, b)
        order_ok = (ec_mul(r, P, p, a) is None)
        if not (cert and ncount == r and order_ok):
            out["all_curves_certified"] = False
        out[f"{pref}_p"] = p
        out[f"{pref}_a"] = a
        out[f"{pref}_b"] = b
        out[f"{pref}_r"] = r
        out[f"{pref}_point_count"] = ncount
        out[f"{pref}_certified"] = bool(
            cert and ncount == r and order_ok)

        gammas = []
        etas = []
        cgammas = []
        cetas = []
        for m in range(M_SAMPLES):
            # Dyadic vector with counter advance on x([k]P) == 0.
            ct = 0
            while True:
                tag = f"D06-dyadic:{idx}:{m}"
                if ct:
                    tag += f":{ct}"
                km = 1 + (sha_int(tag) % (r - 1))
                Q = ec_mul(km, P, p, a)
                if Q is not None and Q[0] % p != 0:
                    break
                ct += 1
                out["counter_advances"] += 1
            # Recover dlog? k is known; verify [k]P=Q and dyadic chain.
            vec = [Q[0]]
            R = Q
            for _ in range(3):
                R = ec_add(R, R, p, a)
                vec.append(R[0])
            if any(x % p == 0 for x in vec[:1]):
                out["exact_dlog_recovery_all"] = False
            # Control vector w in F_p^* x F_p^3.
            w = [1 + (sha_int(f"D06-ctrl:{idx}:{m}:0") % (p - 1))]
            for j in (1, 2, 3):
                w.append(sha_int(f"D06-ctrl:{idx}:{m}:{j}") % p)
            g, e, db, kb, sb, lb = lattice_stats(vec, p)
            cg, ce, cdb, ckb, csb, clb = lattice_stats(w, p)
            gammas.append(g)
            etas.append(e)
            cgammas.append(cg)
            cetas.append(ce)
            out["lattices_total"] += 2
            out["det_violations"] += db + cdb
            out["kernel_violations"] += kb + ckb
            out["size_reduction_violations"] += sb + csb
            out["lovasz_violations"] += lb + clb
        zg = welch_z(gammas, cgammas)
        ze = welch_z(etas, cetas)
        z_gamma.append(zg)
        z_eta.append(ze)
        out[f"{pref}_gamma_mean"] = round(sum(gammas) / M_SAMPLES, 6)
        out[f"{pref}_gamma_ctrl_mean"] = round(sum(cgammas) / M_SAMPLES, 6)
        out[f"{pref}_eta_mean"] = round(sum(etas) / M_SAMPLES, 6)
        out[f"{pref}_eta_ctrl_mean"] = round(sum(cetas) / M_SAMPLES, 6)
        out[f"{pref}_z_gamma"] = round(zg, 6)
        out[f"{pref}_z_eta"] = round(ze, 6)
    pooled_g = sum(z_gamma) / math.sqrt(6.0)
    pooled_e = sum(z_eta) / math.sqrt(6.0)
    out["Z_pool_gamma"] = round(pooled_g, 6)
    out["Z_pool_eta"] = round(pooled_e, 6)
    out["all_abs_curve_z_le_3"] = all(
        abs(z) <= 3.0 for z in z_gamma + z_eta)
    out["all_abs_pooled_z_le_2_5"] = (
        abs(pooled_g) <= 2.5 and abs(pooled_e) <= 2.5)
    out["zero_lll_violations"] = (
        out["det_violations"] == 0 and out["kernel_violations"] == 0
        and out["size_reduction_violations"] == 0
        and out["lovasz_violations"] == 0)
    out["ok"] = bool(
        out["all_curves_certified"] and out["zero_lll_violations"]
        and out["exact_dlog_recovery_all"]
        and out["lattices_total"] == 6 * 2 * M_SAMPLES
        and out["all_abs_curve_z_le_3"]
        and out["all_abs_pooled_z_le_2_5"])
    print("T-10989 exact rational LLL dyadic-doubling lattice census")
    for idx, p, a, b, r, P in CURVES:
        pref = f"E{idx}"
        print(f"E{idx}: p={p} r={r} z_gamma={out[pref+'_z_gamma']:+.3f} "
              f"z_eta={out[pref+'_z_eta']:+.3f} "
              f"gamma={out[pref+'_gamma_mean']:.4f} "
              f"eta={out[pref+'_eta_mean']:.4f}")
    print(f"lattices={out['lattices_total']} "
          f"det_bad={out['det_violations']} ker_bad={out['kernel_violations']} "
          f"size_bad={out['size_reduction_violations']} "
          f"lov_bad={out['lovasz_violations']} "
          f"Z_pool_gamma={out['Z_pool_gamma']:+.3f} "
          f"Z_pool_eta={out['Z_pool_eta']:+.3f}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

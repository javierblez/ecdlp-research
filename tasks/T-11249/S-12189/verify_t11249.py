"""Independent verification script for task T-11249 (D-09 hypothesis).

Computes, for each of 4 certified prime-order curves and each density alpha in {1/4, 1/2}:
  * exact additive energy E(S_{i,alpha}) of the low-x interval factor base,
  * non-trivial Cayley spectral radius lambda(S_{i,alpha}),
  * comparison against M=100 deterministic SHA-256-seeded inversion-symmetric
    random controls of the same size,
  * per-cell z-scores and the 8-cell Stouffer pooled Z-scores.

Pure Python 3 (stdlib + numpy for the FFT spectra). Verifies curve orders,
primality, [r_i]G_i = O, inversion symmetry of all 8 sets, and Parseval's
identity E(S) = r^{-1} sum_m |S_hat(m)|^4 to relative error < 1e-11 on all
8 structured subsets and all 800 controls.

Prints a compact JSON object on the final stdout line.
"""

import hashlib
import json
import math
import random
import statistics

import cmath
import numpy as np

# ---------------------------------------------------------------------------
# Curve data from the task statement: (p, a, b, claimed prime order r)
# ---------------------------------------------------------------------------
CURVES = [
    {"i": 1, "p": 509,  "a": 1, "b": 17,  "r_claim": 503},
    {"i": 2, "p": 701,  "a": 1, "b": 12,  "r_claim": 733},
    {"i": 3, "p": 907,  "a": 1, "b": 1,   "r_claim": 947},
    {"i": 4, "p": 1103, "a": 1, "b": 26,  "r_claim": 1091},
]
ALPHAS = [0.25, 0.5]
M_CONTROLS = 100
PARSEVAL_REL_TOL = 1e-11
Z_THRESH = 3.0       # per-cell |z| threshold
Z_POOL_THRESH = 2.5  # Stouffer pooled |Z| threshold


# ---------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p (short Weierstrass y^2 = x^3 + a x + b)
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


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
        lam = ((3 * x1 * x1 + a) % p) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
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


def curve_points(p, a, b):
    """All affine points of E/F_p plus None for the point at infinity."""
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


# ---------------------------------------------------------------------------
# Spectral statistics (exact energy via pair-sum counts; spectrum via FFT)
# ---------------------------------------------------------------------------
def additive_energy(S, r):
    """E(S) = sum_u r_{S+S}(u)^2 over S subset Z/rZ (exact integer)."""
    S_arr = np.array(sorted(S), dtype=np.int64)
    sums = (S_arr[:, None] + S_arr[None, :]) % r
    counts = np.bincount(sums.ravel(), minlength=r).astype(np.int64)
    return int((counts * counts).sum())


def cayley_spectrum(S, r):
    """S_hat(m) = sum_{s in S} exp(2*pi*i*m*s/r) for all m via FFT."""
    x = np.zeros(r, dtype=np.complex128)
    for s in S:
        x[s] = 1.0
    f = np.fft.fft(x)  # f[m] = sum_s x[s] exp(-2 pi i m s / r); |.| identical
    return f


def parseval_lhs(S, r):
    return additive_energy(S, r)


def parseval_rhs(f, r):
    return (np.abs(f) ** 4).sum() / r


# ---------------------------------------------------------------------------
# Deterministic SHA-256-seeded inversion-symmetric random controls
# ---------------------------------------------------------------------------
def control_subset(r, seed_material):
    """Return an inversion-symmetric subset R = union of sampled pairs {u, r-u}.

    Seeded by SHA-256(seed_material); samples k pairs without replacement where
    2k = |R| is determined by the caller via k. Sample pairs indexed 0..N-1,
    N = (r-1)/2, pair j <-> {j+1, r-(j+1)}.
    """
    digest = hashlib.sha256(seed_material).digest()
    rng = random.Random(int.from_bytes(digest[:8], "big"))
    return rng


# ---------------------------------------------------------------------------
# Main computation
# ---------------------------------------------------------------------------
def main():
    results = []
    all_ok = True
    parseval_max_rel_err = 0.0

    for curve in CURVES:
        i = curve["i"]
        p, a, b = curve["p"], curve["a"], curve["b"]
        r_claim = curve["r_claim"]

        # 1. Certify nonsingularity, order, primality.
        assert (4 * a**3 + 27 * b**2) % p != 0, (i, "singular")
        pts = curve_points(p, a, b)  # pts[0] is None = point at infinity
        r = len(pts)                 # total order including infinity
        assert r == r_claim, (i, "order", r, r_claim)
        assert is_prime(r), (i, "r not prime")
        assert r != p, (i, "anomalous")

        # 2. Canonical generator: minimal x, then minimal y among points with
        #    that x. Since r is odd there is no point with y = 0.
        cand = None
        for P in pts[1:]:
            if cand is None or P[0] < cand[0] or (P[0] == cand[0] and P[1] < cand[1]):
                cand = P
        G = cand
        assert ec_mul(r, G, a, p) is None, (i, "generator order")
        # Since r is prime and G != O, G has order r and generates E(F_p).

        # 3. Discrete log table base G (brute force, r ~ 1e3).
        log_table = {}
        R = None
        for n in range(r):
            log_table[R] = n
            R = ec_add(R, G, a, p)

        for alpha in ALPHAS:
            threshold = math.floor(alpha * p)
            S_pts = [P for P in pts[1:] if 0 <= P[0] < threshold]
            # Inversion symmetry: -S = S (same x-range contains y and p-y).
            neg_set = {((x, (-y) % p)) for (x, y) in S_pts}
            assert neg_set == set(S_pts), (i, alpha, "symmetry")
            k = len(S_pts) // 2
            assert len(S_pts) % 2 == 0 and k >= 1, (i, alpha, "size")
            S = sorted(log_table[P] for P in S_pts)
            assert 0 not in S, (i, alpha, "zero log")
            assert sorted((-s) % r for s in S) == S, (i, alpha, "log symmetry")

            E_S = additive_energy(S, r)
            f = cayley_spectrum(S, r)
            lam_S = float(np.abs(f[1:]).max())  # exclude m = 0

            # Parseval check on the structured subset.
            rel_err = abs(parseval_lhs(S, r) - parseval_rhs(f, r)) / parseval_lhs(S, r)
            parseval_max_rel_err = max(parseval_max_rel_err, rel_err)
            assert rel_err < PARSEVAL_REL_TOL, (i, alpha, "parseval S", rel_err)

            # M = 100 deterministic SHA-256-seeded inversion-symmetric controls.
            N_pairs = (r - 1) // 2
            pair_list = [(u, r - u) for u in range(1, N_pairs + 1)]
            E_ctrl, lam_ctrl = [], []
            for j in range(M_CONTROLS):
                seed_material = ("T-11249|%d|%s|%03d" % (i, alpha, j)).encode()
                rng = control_subset(r, seed_material)
                chosen = rng.sample(range(N_pairs), k)
                R = sorted(s for idx in chosen for s in pair_list[idx])
                assert len(R) == 2 * k
                assert sorted((-s) % r for s in R) == R
                fR = cayley_spectrum(R, r)
                rel_err = abs(parseval_lhs(R, r) - parseval_rhs(fR, r)) / parseval_lhs(R, r)
                parseval_max_rel_err = max(parseval_max_rel_err, rel_err)
                assert rel_err < PARSEVAL_REL_TOL, (i, alpha, j, "parseval R", rel_err)
                E_ctrl.append(additive_energy(R, r))
                lam_ctrl.append(float(np.abs(fR[1:]).max()))

            mean_E = statistics.mean(E_ctrl)
            std_E = statistics.pstdev(E_ctrl)  # control set as reference distribution
            mean_lam = statistics.mean(lam_ctrl)
            std_lam = statistics.pstdev(lam_ctrl)
            z_E = (E_S - mean_E) / std_E if std_E > 0 else 0.0
            z_lam = (lam_S - mean_lam) / std_lam if std_lam > 0 else 0.0

            cell_ok = abs(z_E) <= Z_THRESH and abs(z_lam) <= Z_THRESH
            all_ok &= cell_ok
            results.append({
                "cell": i, "alpha": alpha,
                "size": len(S), "k": k,
                "E_S": int(E_S), "E_ctrl_mean": float(round(mean_E, 6)),
                "E_ctrl_std": float(round(std_E, 6)),
                "z_E": float(round(z_E, 6)),
                "lambda_S": float(round(lam_S, 6)),
                "lam_ctrl_mean": float(round(mean_lam, 6)),
                "lam_ctrl_std": float(round(std_lam, 6)),
                "z_lambda": float(round(z_lam, 6)),
                "parseval_rel_err": float(rel_err),
                "cell_ok": bool(cell_ok),
            })

    # 4. Stouffer pooled Z-scores across all 8 cells.
    zE = [c["z_E"] for c in results]
    zL = [c["z_lambda"] for c in results]
    Z_E = sum(zE) / math.sqrt(len(zE))
    Z_lam = sum(zL) / math.sqrt(len(zL))
    pooled_ok = abs(Z_E) <= Z_POOL_THRESH and abs(Z_lam) <= Z_POOL_THRESH

    supported = bool(all_ok and pooled_ok and parseval_max_rel_err < PARSEVAL_REL_TOL)
    outcome = "supports" if supported else "refutes"

    out = {
        "task": "T-11249",
        "curves": [(c["i"], c["p"], c["r_claim"]) for c in CURVES],
        "M_controls": M_CONTROLS,
        "cells": results,
        "Stouffer_Z_E": float(round(Z_E, 6)),
        "Stouffer_Z_lambda": float(round(Z_lam, 6)),
        "parseval_max_rel_err": float(parseval_max_rel_err),
        "all_cells_within_threshold": bool(all_ok),
        "pooled_within_threshold": bool(pooled_ok),
        "outcome": outcome,
        "ok": supported,
    }
    print(json.dumps(out, indent=2))
    # Compact machine-readable result on the final stdout line.
    print(json.dumps({"ok": supported, "outcome": outcome}))


if __name__ == "__main__":
    main()

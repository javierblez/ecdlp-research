#!/usr/bin/env python3
"""
T-10224: Hybrid additive-group / field-coordinate character sums on prime-order E(F_p).

Pure Python 3 standard library only.  For eight certified prime-order non-anomalous
short-Weierstrass curves (p in [503,1999], four with t>0 and four with t<0) and
c in {1,2,3} it:

  * certifies #E(F_p) = r, r prime, r != p, and a generator G (rG = O);
  * computes S(c,k) = sum_{n=1}^{r-1} exp(2*pi*i*(c*x(nG)/p + k*n/r)) for all
    k = 0..r-1 by an exact O(r^2) DFT (precomputed twiddles), and verifies
        sum_k |S(c,k)|^2 = r(r-1),
        S(c,r-k) = S(c,k),
        |S(c,0)| <= 3*sqrt(p),
    to within 1e-9;
  * computes M(E,c) = max_{1<=k<=(r-1)/2} |S(c,k)| / sqrt(r);
  * builds B=20 seeded random negation-symmetric permutations of the half-multiset
    {x(nG): 1<=n<=(r-1)/2} (extended by f(r-n)=f(n)) per cell, computes the null
    M values with a Bluestein/FFT DFT (O(r log r)), and forms the z-score
        z = (M - mean(null)) / pstdev(null);
  * reports the per-cell table, the number of |z|<=3 cells, and the pooled mean z.

The final stdout line is a JSON object prefixed with ECDLP_RESULT_JSON:
{"ok": true, ...}.  Diagnostics go to stderr.
"""

import cmath
import json
import math
import random
import sys
import time

# ----------------------------------------------------------------------------
# Curve table: (p, a, b, r, t) with r = #E(F_p) prime, r != p, and
# t = p + 1 - r.  Chosen with 4 t>0 and 4 t<0, p spread over [503,1999].
# ----------------------------------------------------------------------------
CURVES = [
    (601, 1, 18, 563, 39),    # t > 0
    (1103, 1, 26, 1091, 13),  # t > 0
    (1601, 1, 48, 1553, 49),  # t > 0
    (1999, 1, 36, 1973, 27),  # t > 0
    (523, 1, 42, 557, -33),   # t < 0
    (881, 1, 13, 883, -1),    # t < 0
    (1361, 1, 22, 1433, -71), # t < 0
    (1867, 1, 1, 1873, -5),   # t < 0
]
C_VALUES = (1, 2, 3)
B_NULLS = 20
SEED_BASE = 10224
TOL = 1e-9
Z_LIMIT = 3.0
MIN_PASS_CELLS = 22
POOLED_LO, POOLED_HI = -0.75, 0.75


def log(*args):
    print(*args, file=sys.stderr, flush=True)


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


def count_points(p, a, b):
    """Exact #E(F_p) for y^2 = x^3 + a x + b, including infinity."""
    n = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            n += 1
        else:
            ls = pow(rhs, (p - 1) // 2, p)
            if ls == 1:
                n += 2
    return n


def inv(a, p):
    return pow(a % p, p - 2, p)


def add_point(P, Q, p, a):
    """Affine addition on y^2 = x^3 + a x + b; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        if y1 % p == 0:
            return None
        m = (3 * x1 * x1 + a) * inv(2 * y1, p) % p
    else:
        m = (y2 - y1) * inv(x2 - x1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def generator_and_x_table(p, a, b, r):
    """Return (x_1,...,x_{r-1}) for a generator G, after certifying rG=O."""
    # smallest non-identity affine point with y != 0
    G = None
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = pow(rhs, (p - 1) // 2, p)
        if y * y % p != rhs:
            continue
        if y == 0:
            continue
        G = (x, y)
        break
    if G is None:
        raise RuntimeError("no affine point found")
    xs = []
    P = G
    for _ in range(r - 1):
        xs.append(P[0])
        P = add_point(P, G, p, a)
    if P is not None:
        raise RuntimeError("rG != O")
    return xs


# ----------------------------------------------------------------------------
# Bluestein / chirp-z DFT for the random-permutation null maxima.
# S_k = sum_{n=0}^{r-1} g_n w^{kn}, w = exp(2*pi*i/r), with g_0 = 0.
# Using q = exp(pi*i/r) and kn = (k^2+n^2-(k-n)^2)/2:
#   S_k = q^{k^2} * sum_n (g_n q^{n^2}) q^{-(k-n)^2}.
# The convolution is linear over b on [-(r-1), r-1] (shifted by r-1), so the
# FFT size is a power of two >= 3r-2.
# ----------------------------------------------------------------------------
class Bluestein:
    def __init__(self, r):
        self.r = r
        N = 1
        while N < 3 * r - 2:
            N <<= 1
        self.N = N
        bits = N.bit_length() - 1
        rev = [0] * N
        for i in range(1, N):
            rev[i] = (rev[i >> 1] >> 1) | ((i & 1) << (bits - 1))
        stages = []
        length = 2
        while length <= N:
            half = length >> 1
            ang = 2.0 * math.pi / length
            fwd = [cmath.exp(1j * ang * j) for j in range(half)]
            inv = [cmath.exp(-1j * ang * j) for j in range(half)]
            stages.append((half, fwd, inv))
            length <<= 1
        self.rev = rev
        self.stages = stages

        self.qn2 = [cmath.exp(1j * math.pi * n * n / r) for n in range(r)]
        # B[j] = q^{-(j-(r-1))^2}, j = 0..2r-2
        self.B = [cmath.exp(-1j * math.pi * (j - (r - 1)) ** 2 / r)
                  for j in range(2 * r - 1)]
        Bf = [0j] * N
        for j, b in enumerate(self.B):
            Bf[j] = b
        self._fft(Bf, False)
        self.Bf = Bf
        self.qk2 = [cmath.exp(1j * math.pi * k * k / r) for k in range(r)]

    def _fft(self, a, invert):
        rev, stages = self.rev, self.stages
        n = len(a)
        for i in range(n):
            j = rev[i]
            if i < j:
                a[i], a[j] = a[j], a[i]
        length = 2
        for half, fwd, inv in stages:
            roots = inv if invert else fwd
            for i in range(0, n, length):
                for j in range(i, i + half):
                    w = roots[j - i]
                    u = a[j]
                    v = a[j + half] * w
                    a[j] = u + v
                    a[j + half] = u - v
            length <<= 1
        if invert:
            invn = 1.0 / n
            for i in range(n):
                a[i] *= invn

    def dft(self, g):
        r = self.r
        A = [0j] * self.N
        for n in range(r):
            A[n] = g[n] * self.qn2[n]
        self._fft(A, False)
        Bf = self.Bf
        for i in range(self.N):
            A[i] *= Bf[i]
        self._fft(A, True)
        off = r - 1
        S = [0j] * r
        qk2 = self.qk2
        for k in range(r):
            S[k] = qk2[k] * A[k + off]
        return S


def dft_naive(g, r, W):
    """Exact O(r^2) DFT S_k = sum_n g_n W[(k*n) mod r]."""
    S = [0j] * r
    for k in range(r):
        s = 0j
        idx = 0
        for n in range(r):
            s += g[n] * W[idx]
            idx += k
            if idx >= r:
                idx -= r
        S[k] = s
    return S


def peak(S, r):
    h = (r - 1) // 2
    return max(abs(S[k]) for k in range(1, h + 1)) / math.sqrt(r)


def null_permutation(xs_half, rng, r):
    """Random permutation of the half-multiset, extended by f(r-n)=f(n)."""
    h = len(xs_half)
    perm = rng.sample(range(h), h)
    f = [0] * (r - 1)
    for n in range(1, h + 1):
        val = xs_half[perm[n - 1]]
        f[n - 1] = val
        f[r - n - 1] = val
    return f


def pstdev(vals):
    m = sum(vals) / len(vals)
    return math.sqrt(sum((v - m) ** 2 for v in vals) / len(vals))


def main():
    t_start = time.time()
    log("T-10224 solver starting (pure stdlib)")

    cells = []
    curve_info = []
    max_parseval_res = 0.0
    max_sym_res = 0.0
    max_weil_ratio = 0.0
    all_ok = True

    for ci, (p, a, b, r, t) in enumerate(CURVES):
        if not is_prime(p):
            raise RuntimeError(f"p={p} is not prime")
        if not is_prime(r):
            raise RuntimeError(f"r={r} is not prime")
        if r == p:
            raise RuntimeError("anomalous curve (r=p)")
        if count_points(p, a, b) != r:
            raise RuntimeError(f"point count mismatch for p={p} a={a} b={b}")

        xs = generator_and_x_table(p, a, b, r)
        if len(xs) != r - 1:
            raise RuntimeError("bad x-table length")
        # x(nG) = x((r-n)G) for n=1..r-1
        for n in range(1, r):
            if xs[n - 1] != xs[r - n - 1]:
                raise RuntimeError("x-table is not negation-symmetric")

        h = (r - 1) // 2
        W = [cmath.exp(2j * math.pi * k / r) for k in range(r)]
        bl = Bluestein(r)

        curve_cells = []
        for c in C_VALUES:
            g = [0j] * r
            for n in range(1, r):
                g[n] = cmath.exp(2j * math.pi * c * xs[n - 1] / p)

            # Exact DFT for the real curve/character cell.
            S = dft_naive(g, r, W)
            parseval_res = abs(sum(abs(S[k]) ** 2 for k in range(r)) - r * (r - 1))
            sym_res = max(abs(S[k] - S[(r - k) % r]) for k in range(1, r))
            weil_val = abs(S[0])
            weil_ratio = weil_val / (3.0 * math.sqrt(p))
            M = peak(S, r)

            max_parseval_res = max(max_parseval_res, parseval_res)
            max_sym_res = max(max_sym_res, sym_res)
            max_weil_ratio = max(max_weil_ratio, weil_ratio)
            if parseval_res > TOL or sym_res > TOL or weil_val > 3.0 * math.sqrt(p):
                all_ok = False
                log(f"VERIFICATION FAIL p={p} c={c}: parseval={parseval_res:.3e} "
                    f"sym={sym_res:.3e} weil={weil_val:.6f}")

            # Null model: 20 seeded permutations for this cell.
            null_M = []
            for bidx in range(B_NULLS):
                seed = SEED_BASE + 1000 * ci + 100 * c + bidx
                rng = random.Random(seed)
                f = null_permutation(xs[:h], rng, r)
                gn = [0j] * r
                for n in range(1, r):
                    gn[n] = cmath.exp(2j * math.pi * c * f[n - 1] / p)
                Sn = bl.dft(gn)
                null_M.append(peak(Sn, r))
            mu = sum(null_M) / B_NULLS
            sd = pstdev(null_M)
            z = (M - mu) / sd if sd > 0 else 0.0

            cell = {
                "curve_index": ci,
                "p": p, "a": a, "b": b, "r": r, "t": t,
                "c": c,
                "M": M,
                "null_mean": mu,
                "null_sd": sd,
                "z": z,
                "parseval_residual": parseval_res,
                "negation_symmetry_residual": sym_res,
                "weil_abs_S0": weil_val,
                "weil_bound": 3.0 * math.sqrt(p),
                "weil_ratio": weil_ratio,
                "null_min": min(null_M),
                "null_max": max(null_M),
            }
            cells.append(cell)
            curve_cells.append(cell)

        curve_info.append({
            "p": p, "a": a, "b": b, "r": r, "t": t,
            "generator_order_checked": True,
            "point_count_checked": True,
            "prime_order_checked": True,
            "non_anomalous_checked": r != p,
        })
        log(f"curve {ci+1}/8 p={p} r={r} t={t:+d} done")

    z_vals = [cell["z"] for cell in cells]
    pass_cells = sum(1 for z in z_vals if abs(z) <= Z_LIMIT)
    pooled_mean = sum(z_vals) / len(z_vals)
    max_abs_z = max(abs(z) for z in z_vals)
    supports = (pass_cells >= MIN_PASS_CELLS
                and POOLED_LO <= pooled_mean <= POOLED_HI
                and all_ok)
    outcome = "supports" if supports else ("inconclusive" if all_ok else "verification_failed")

    elapsed = time.time() - t_start
    result = {
        "ok": bool(supports and all_ok),
        "task": "T-10224",
        "outcome": outcome,
        "n_curves": len(CURVES),
        "n_cells": len(cells),
        "n_positive_t": sum(1 for c in CURVES if c[4] > 0),
        "n_negative_t": sum(1 for c in CURVES if c[4] < 0),
        "pass_cells_abs_z_le_3": pass_cells,
        "min_pass_cells_required": MIN_PASS_CELLS,
        "pooled_mean_z": pooled_mean,
        "pooled_mean_z_range": [POOLED_LO, POOLED_HI],
        "max_abs_z": max_abs_z,
        "max_parseval_residual": max_parseval_res,
        "max_negation_symmetry_residual": max_sym_res,
        "max_weil_ratio": max_weil_ratio,
        "parseval_tolerance": TOL,
        "symmetry_tolerance": TOL,
        "B_nulls": B_NULLS,
        "seed_base": SEED_BASE,
        "seed_scheme": "seed = 10224 + 1000*curve_index + 100*c + null_index",
        "curves": curve_info,
        "cells": cells,
        "runtime_seconds": elapsed,
        "conclusion": (
            "On these eight certified prime-order non-anomalous curves and 24 "
            "curve-character cells, the hybrid character sums satisfy the exact "
            "Parseval, negation-symmetry, and Weil checks, and the normalized "
            "spectral peaks are statistically consistent with the seeded "
            "negation-symmetric permutation null (|z|<=3 in "
            f"{pass_cells}/24 cells; pooled mean z={pooled_mean:.6f}). "
            "The hypothesis is supported for this finite test."
        ) if supports else (
            "The pre-registered support criteria were not met; see the per-cell "
            "table and verification residuals."
        ),
    }

    # Diagnostics to stderr; exactly one JSON result line on stdout.
    log(f"curves={len(CURVES)} cells={len(cells)} pass_cells={pass_cells}/24 "
        f"pooled_mean_z={pooled_mean:.9f} max_abs_z={max_abs_z:.6f} "
        f"max_parseval_res={max_parseval_res:.3e} "
        f"max_sym_res={max_sym_res:.3e} max_weil_ratio={max_weil_ratio:.6f} "
        f"outcome={outcome} runtime={elapsed:.2f}s")
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

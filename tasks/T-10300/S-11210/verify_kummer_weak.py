#!/usr/bin/env python3
"""
T-10300 verifier: weaker Kummer-line rational interpolation degree bound.

Setup. For a prime-order curve E/F_p with #E(F_p)=r prime and N=(r-1)/2,
let x_1,...,x_N be the distinct x-coordinates of kP for k=1..N (P a
generator). For a scalar n in {1,...,N}, sigma_n is the permutation of
these x-values defined by sigma_n(x(kP)) = x(nkP). A rational function
A(x)/B(x) (not both zero) of degree <= d matches sigma_n on all N points
iff the N x 2(d+1) homogeneous system

    A(x_i) - sigma_n(x_i) * B(x_i) = 0,   i=1..N,

has a nonzero solution. Thus full column rank => deg_rat(sigma_n) > d,
and rank deficiency gives an explicit witness deg_rat(sigma_n) <= d.

We test the weakened bound deg_rat(sigma_n) >= floor(N/2)-3 for every
non-small scalar n (n^2 > floor((N-1)/2)), i.e. full column rank at
d = floor(N/2)-4, on the deterministic 12 prime-order curves over the
six primes p in {101,103,107,109,113,127} (two curves per prime).

We also (a) re-verify the known counterexample to the stronger bound
at d = floor(N/2)-3 (p=101, a=1, b=32, n=40), and (b) for every scalar
deficient at d = floor(N/2)-4, test d = floor(N/2)-5 as well to record
whether deg_rat <= floor(N/2)-5.

Pure Python + numpy. Prints compact JSON on the final stdout line.
"""
import json
import math

import numpy as np


# ---------------- finite field / elliptic curve primitives ----------------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def tonelli_shanks(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c = s, pow(z, q, p)
    t, r = pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i
    return r


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    addend = P
    while k:
        if k & 1:
            R = ec_add(R, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return R


def curve_order_trace(p, a, b):
    s = 0
    for x in range(p):
        s += legendre((x * x * x + a * x + b) % p, p)
    r = p + 1 + s
    return r, -s


def find_generator(p, a, b):
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        if legendre(f, p) == 1:
            return (x, tonelli_shanks(f, p))
    return None


# ---------------- GF(p) linear algebra ----------------

def gf_rref(M, p):
    M = np.array(M, dtype=np.int64) % p
    nrows, ncols = M.shape
    pr = 0
    pivots = []
    for col in range(ncols):
        if pr >= nrows:
            break
        seg = M[pr:, col]
        nz = np.flatnonzero(seg)
        if nz.size == 0:
            continue
        prow = pr + int(nz[0])
        if prow != pr:
            M[[pr, prow]] = M[[prow, pr]]
        inv = pow(int(M[pr, col]), -1, p)
        M[pr] = (M[pr] * inv) % p
        nz_all = np.flatnonzero(M[:, col])
        nz_all = nz_all[nz_all != pr]
        if nz_all.size:
            fac = M[nz_all, col]
            M[nz_all] = (M[nz_all] - fac[:, None] * M[pr][None, :]) % p
        pivots.append(col)
        pr += 1
    return M, pivots


def gf_rank(M, p):
    return len(gf_rref(M, p)[1])


def gf_nullvector(M, p):
    R, pivots = gf_rref(M, p)
    nrows, ncols = R.shape
    pset = set(pivots)
    frees = [c for c in range(ncols) if c not in pset]
    if not frees:
        return None
    f = frees[0]
    v = np.zeros(ncols, dtype=np.int64)
    v[f] = 1
    for i, c in enumerate(pivots):
        v[c] = (-int(R[i, f])) % p
    return v


def build_matrix(xarr, n, d, p, r):
    N = xarr.shape[0]
    karr = np.arange(1, N + 1, dtype=np.int64)
    m = (n * karr) % r
    m = np.where(m == 0, r, m)
    m = np.where(m > N, r - m, m)
    sigma = xarr[m - 1]
    V = np.ones((N, d + 1), dtype=np.int64)
    for j in range(1, d + 1):
        V[:, j] = (V[:, j - 1] * xarr) % p
    M = np.empty((N, 2 * (d + 1)), dtype=np.int64)
    M[:, :d + 1] = V
    M[:, d + 1:] = (-sigma[:, None] * V) % p
    return M % p


def eval_poly(coeffs, x, p):
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + int(c)) % p
    return acc


# ---------------- deterministic 12-curve collection ----------------

PRIMES = [101, 103, 107, 109, 113, 127]


def collect_curves():
    curves = []
    for p in PRIMES:
        found = 0
        sqrt2p = math.sqrt(2 * p)
        for a in range(1, p):
            if found >= 2:
                break
            a3 = (a * a * a) % p
            for b in range(1, p):
                if found >= 2:
                    break
                if (4 * a3 + 27 * b * b) % p == 0:
                    continue
                r, t = curve_order_trace(p, a, b)
                if not is_prime(r) or abs(t) >= sqrt2p:
                    continue
                P = find_generator(p, a, b)
                N = (r - 1) // 2
                xvals = []
                cur = P
                for k in range(1, N + 1):
                    xvals.append(cur[0])
                    if k < N:
                        cur = ec_add(cur, P, a, p)
                assert len(set(xvals)) == N
                curves.append({"p": p, "a": a, "b": b, "r": r, "t": t,
                               "N": N, "P": P, "xvals": xvals})
                found += 1
    # Guarantee exactly the required order: two per prime.
    assert len(curves) == 12
    assert sorted({c["p"] for c in curves}) == PRIMES
    return curves


def direct_sigma_check(xvals, n, p, a, b, r, P, N):
    """Independently check sigma_n(x_k) == x(n*(kP)) by direct scalar multiplication."""
    for k in (1, min(N, 2), N):
        R = ec_mul(n * k, P, a, p)
        m = (n * k) % r
        if m > N:
            m = r - m
        assert R is not None and R[0] == xvals[m - 1]


def main():
    curves = collect_curves()
    summary_curves = []
    deficits_weak = []      # deficiency at d = floor(N/2)-4
    deficits_floor5 = []    # deficiency at d = floor(N/2)-5 among those
    total_non_small = 0
    total_full = 0
    min_rank_margin = None
    min_exact_deg = None
    min_exact_gap = None
    known_counterexample = None

    for c in curves:
        p, a, b, r, N = c["p"], c["a"], c["b"], c["r"], c["N"]
        xarr = np.array(c["xvals"], dtype=np.int64)
        f2 = N // 2
        d = f2 - 4
        small_limit = (N - 1) // 2
        cols = 2 * d + 2
        assert d >= 0 and N >= cols

        curve_res = {
            "p": p, "a": a, "b": b, "r": r, "t": c["t"], "N": N,
            "d_target": d, "cols": cols, "small_limit": small_limit,
            "non_small_scalars": 0, "full_rank_count": 0,
            "deficient": [],
        }

        for n in range(1, N + 1):
            if n * n <= small_limit:
                continue
            total_non_small += 1
            curve_res["non_small_scalars"] += 1
            M = build_matrix(xarr, n, d, p, r)
            R, piv = gf_rref(M, p)
            rank = len(piv)
            margin = rank - cols
            if min_rank_margin is None or margin < min_rank_margin:
                min_rank_margin = margin
            if rank == cols:
                curve_res["full_rank_count"] += 1
                total_full += 1
            else:
                v = gf_nullvector(M, p)
                assert v is not None
                A = [int(x) for x in v[:d + 1]]
                B = [int(x) for x in v[d + 1:2 * d + 2]]
                assert any(A) or any(B)
                # Verify witness directly against x-values and sigma computed by
                # direct scalar multiplication x((n*k)P) for all k.
                ok = True
                for k in range(1, N + 1):
                    sig = ec_mul(n * k, c["P"], a, p)[0]
                    xk = int(xarr[k - 1])
                    if eval_poly(A, xk, p) != (sig * eval_poly(B, xk, p)) % p:
                        ok = False
                        break
                direct_sigma_check(c["xvals"], n, p, a, b, r, c["P"], N)
                # Test the literal floor(N/2)-5 threshold too.
                d5 = f2 - 5
                rank5 = None
                null5_ok = None
                if d5 >= 0:
                    M5 = build_matrix(xarr, n, d5, p, r)
                    rank5 = int(gf_rank(M5, p))
                    cols5 = 2 * d5 + 2
                    if rank5 < cols5:
                        v5 = gf_nullvector(M5, p)
                        null5_ok = bool(np.all((M5 @ v5) % p == 0))
                        deficits_floor5.append({
                            "p": p, "a": a, "b": b, "r": r, "N": N,
                            "n": n, "d": d5, "cols": cols5, "rank": rank5,
                            "null_ok": null5_ok,
                        })
                # Determine exact deg_rat for deficient scalars: descend from
                # d_target-1 until first full column rank (d_exact = d+1).
                exact_deg = d
                dd = d - 1
                while dd >= 0:
                    Md = build_matrix(xarr, n, dd, p, r)
                    if gf_rank(Md, p) == 2 * dd + 2:
                        exact_deg = dd + 1
                        break
                    exact_deg = dd
                    dd -= 1
                rec = {
                    "p": p, "a": a, "b": b, "r": r, "N": N, "n": n,
                    "d": d, "cols": cols, "rank": rank, "witness_ok": ok,
                    "exact_deg_rat": exact_deg,
                    "gap_exact_minus_floorN2": exact_deg - f2,
                    "d_floorN2_minus5": d5, "rank_at_minus5": rank5,
                    "cols_at_minus5": (2 * d5 + 2) if d5 >= 0 else None,
                    "witness_at_minus5_ok": null5_ok,
                    "A_deg_le_d": A, "B_deg_le_d": B,
                }
                curve_res["deficient"].append(rec)
                deficits_weak.append(rec)
                if min_exact_deg is None or exact_deg < min_exact_deg:
                    min_exact_deg = exact_deg
                    min_exact_gap = exact_deg - f2

        # (a) Reproduce the known stronger-bound counterexample if this is the curve.
        if (p, a, b) == (101, 1, 32):
            n = 40
            dc = f2 - 3
            Mc = build_matrix(xarr, n, dc, p, r)
            rc = int(gf_rank(Mc, p))
            colsc = 2 * dc + 2
            vc = gf_nullvector(Mc, p)
            known_counterexample = {
                "p": p, "a": a, "b": b, "r": r, "N": N, "n": n,
                "d": dc, "cols": colsc, "rank": rc,
                "deficient": rc < colsc,
                "A": [int(x) for x in vc[:dc + 1]] if rc < colsc else None,
                "B": [int(x) for x in vc[dc + 1:2 * dc + 2]] if rc < colsc else None,
            }
            # Direct check of the witness by direct scalar multiplication.
            if rc < colsc:
                A, B = known_counterexample["A"], known_counterexample["B"]
                bad = 0
                for k in range(1, N + 1):
                    sig = ec_mul(n * k, c["P"], a, p)[0]
                    xk = c["xvals"][k - 1]
                    if eval_poly(A, xk, p) != (sig * eval_poly(B, xk, p)) % p:
                        bad += 1
                known_counterexample["witness_violations"] = bad

        summary_curves.append(curve_res)

    bound_holds = len(deficits_weak) == 0
    print(json.dumps({
        "task": "T-10300",
        "primes": PRIMES,
        "curves_tested": len(summary_curves),
        "curves": [
            {k: v for k, v in c.items()} for c in summary_curves
        ],
        "total_non_small_scalars": total_non_small,
        "full_rank_count_at_d_minus4": total_full,
        "deficiency_count_at_d_minus4": len(deficits_weak),
        "deficiency_count_at_d_minus5": len(deficits_floor5),
        "min_rank_margin": min_rank_margin,
        "min_exact_deg_rat_among_deficient": min_exact_deg,
        "min_gap_exact_minus_floorN2": min_exact_gap,
        "weaker_bound_holds": bound_holds,
        "known_counterexample_at_d_minus3": known_counterexample,
    }, indent=1))
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": True,
        "curves_tested": len(summary_curves),
        "total_non_small_scalars": total_non_small,
        "deficiency_count_at_d_minus4": len(deficits_weak),
        "deficiency_count_at_d_minus5": len(deficits_floor5),
        "min_exact_deg_rat_among_deficient": min_exact_deg,
        "weaker_bound_holds": bound_holds,
        "known_counterexample_deficient": bool(known_counterexample and known_counterexample["deficient"]),
    }))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

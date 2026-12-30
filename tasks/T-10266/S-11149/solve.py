#!/usr/bin/env python3
"""
T-10266 verifier: Kummer-line rational interpolation degree barrier.

Tests the hypothesis:
  For every prime-order curve E/F_p : y^2 = x^3 + a*x + b with
  p in [101, 307], j(E) notin {0, 1728}, |t| < sqrt(2p),
  and every non-small scalar n (n^2 > floor((N-1)/2), N=(r-1)/2, r=#E prime),
  the rational interpolation degree satisfies
      deg_rat(sigma_n) >= floor(N/2) - 2.

deg_rat(sigma_n) = smallest d >= 0 such that there exist polynomials
A, B in F_p[x] of degree <= d, not both zero, with
    A(x_i) - sigma_n(x_i) * B(x_i) == 0   for all x_i in X,
where X = {x(P) : P in E(F_p) \ {O}} (N distinct values) and
sigma_n(x(P)) = x(nP).

Method: for each non-small scalar n, build the N x (2d+2) homogeneous
linear system (coefficients of A then B) over F_p and test full column
rank at d = floor(N/2) - 3. Full column rank  <=>  no non-trivial
(A,B)  <=>  deg_rat > floor(N/2)-3  <=>  deg_rat >= floor(N/2)-2.
A rank deficiency at d = floor(N/2)-3 is an explicit counterexample.

Also computes the exact min(deg_rat - floor(N/2)) by testing
d = floor(N/2)-2 and d = floor(N/2)-1, and sanity-checks that small
scalars satisfy deg_rat = n^2 (division-polynomial map).

Prints ECDLP_RESULT_JSON: {...} on the final stdout line.
"""

import json
import math
import sys


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    if v == p - 1:
        return -1
    return v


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


def primes_upto(lo, hi):
    out = []
    for n in range(max(2, lo), hi + 1):
        if is_prime(n):
            out.append(n)
    return out


# ---------- elliptic curve over F_p (affine, point at infinity = None) ----------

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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    # double-and-add, returns None for k == 0 or result O
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def curve_order(a, b, p):
    # #E = p + 1 + sum_x chi(x^3 + a*x + b), chi = legendre
    s = 0
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        s += legendre(f, p)
    return p + 1 + s  # = p + 1 - t,  t = -s


def j_invariant(a, b, p):
    num = (4 * pow(a, 3, p)) % p
    den = (num + 27 * pow(b, 2, p)) % p
    if den == 0:
        return None  # singular
    return (1728 * num * pow(den, p - 2, p)) % p


def find_curves(need_curves=12, need_primes=6):
    """Collect qualifying curves, smallest primes first, 2 per prime."""
    primes = primes_upto(101, 307)
    curves = []
    used_primes = set()
    for p in primes:
        if len(used_primes) >= need_primes:
            break
        bound = math.sqrt(2 * p)
        found = 0
        for a in range(1, p):
            if found >= 2:
                break
            for b in range(1, p):
                den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                if den == 0:
                    continue  # singular
                # j notin {0,1728}  <=>  a != 0 and b != 0 (already true)
                r = curve_order(a, b, p)
                if not is_prime(r):
                    continue
                t = p + 1 - r
                if abs(t) >= bound:
                    continue
                curves.append({"p": p, "a": a, "b": b, "r": r, "t": t})
                found += 1
                used_primes.add(p)
                break
        # continue to next prime
    return curves


# ---------- rank over F_p ----------

def rank_mod_p(M, p):
    M = [row[:] for row in M]
    nrows = len(M)
    if nrows == 0:
        return 0
    ncols = len(M[0])
    rank = 0
    col = 0
    for row in range(nrows):
        if col >= ncols:
            break
        piv = -1
        for i in range(row, nrows):
            if M[i][col] % p:
                piv = i
                break
        if piv == -1:
            col += 1
            row -= 1
            continue
        M[row], M[piv] = M[piv], M[row]
        pivval = M[row][col] % p
        if pivval != 1:
            inv = pow(pivval, p - 2, p)
            M[row] = [(v * inv) % p for v in M[row]]
        prow = M[row]
        for i in range(row + 1, nrows):
            f = M[i][col] % p
            if f:
                Mi = M[i]
                M[i] = [(a - f * b) % p for a, b in zip(Mi, prow)]
        rank += 1
        col += 1
    return rank


def has_full_column_rank(matrix, p):
    ncols = len(matrix[0])
    return rank_mod_p(matrix, p) == ncols


# ---------- Kummer line + sigma_n ----------

def kummer_data(a, b, p, r):
    # find a generator (any non-O point has prime order r)
    G = None
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        # find y with y^2 = f
        y = None
        for yy in range(p):
            if (yy * yy) % p == f:
                y = yy
                break
        if y is not None:
            G = (x, y)
            break
    assert G is not None
    # T[m] = x(mG) for m = 1..r-1 ; T[m] == T[r-m]
    T = [None] * r
    P = G
    T[1] = G[0]
    for m in range(2, r):
        P = ec_add(P, G, a, p)
        T[m] = P[0] if P is not None else None
    N = (r - 1) // 2
    X = [T[k] for k in range(1, N + 1)]  # distinct affine x-coordinates
    return G, T, X


def sigma_value(n, k, r, T):
    # sigma_n(x(kG)) = x(nkG) = x(mG), m = nk mod r, using x(mG)=x((r-m)G)
    m = (n * k) % r
    if m == 0:
        return None  # cannot happen for n,k in 1..N with r prime
    mm = m if m <= N_global else r - m
    return T[mm]


N_global = 0  # set per curve


def build_matrix(X, sig, d, p):
    N = len(X)
    ncols = 2 * (d + 1)
    M = []
    for i in range(N):
        xi = X[i]
        si = sig[i]
        row = [0] * ncols
        # powers of xi
        xp = 1
        for k in range(d + 1):
            row[k] = xp
            xp = (xp * xi) % p
        sp = 1
        for k in range(d + 1):
            row[d + 1 + k] = (-si * sp) % p
            sp = (sp * xi) % p
        M.append(row)
    return M


def exact_deg_rat_non_small(X, sig, p, N, d_floor):
    """
    For a non-small scalar, determine deg_rat knowing:
      - full column rank at d = d_floor - 3 (already checked => bound holds)
      - dependent at d = d_floor (always, parameter counting)
    Find smallest d in [d_floor-2, d_floor] with dependency.
    Returns deg_rat.
    """
    # d_floor - 3 independent already confirmed by caller.
    for d in range(d_floor - 2, d_floor + 1):
        M = build_matrix(X, sig, d, p)
        if not has_full_column_rank(M, p):
            return d
    return d_floor  # fallback


def deg_rat_small(X, sig, p, N, n):
    """Exact deg_rat for small scalar n by scanning d = 0 .. n^2."""
    n2 = n * n
    for d in range(0, n2 + 1):
        M = build_matrix(X, sig, d, p)
        if not has_full_column_rank(M, p):
            return d
    return n2  # fallback (division poly guarantees <= n^2)


def main():
    global N_global
    curves = find_curves(need_curves=12, need_primes=6)
    assert len(curves) >= 12, f"only {len(curves)} curves found"
    curves = curves[:12]

    distinct_primes = sorted({c["p"] for c in curves})
    assert len(distinct_primes) >= 6

    all_results = []  # per curve summary
    global_min_contrib = None  # min of deg_rat - floor(N/2)
    counterexample = None
    total_non_small = 0
    total_checked = 0

    for c in curves:
        p, a, b, r = c["p"], c["a"], c["b"], c["r"]
        N = (r - 1) // 2
        N_global = N
        d_floor = N // 2
        d_boundary = d_floor - 3  # test full column rank here
        threshold = (N - 1) // 2  # n^2 > threshold => non-small

        G, T, X = kummer_data(a, b, p, r)
        # precompute sig[n][k] for n,k in 1..N  (sigma_n(X[k]) = x(nkG))
        # sig_by_n[n] = list over k=1..N
        sig_by_n = {}
        for n in range(1, N + 1):
            sig = []
            for k in range(1, N + 1):
                m = (n * k) % r
                mm = m if m <= N else r - m
                sig.append(T[mm])
            sig_by_n[n] = sig

        curve_result = {
            "p": p, "a": a, "b": b, "r": r, "t": c["t"],
            "N": N, "d_floor": d_floor, "boundary_d": d_boundary,
            "j0": (a == 0), "j1728": (b == 0),
            "non_small": [],
            "small_check": [],
        }

        # sanity check: small scalars deg_rat == n^2
        small_ok = True
        for n in range(1, N + 1):
            if n * n <= threshold:
                sig = sig_by_n[n]
                exact = deg_rat_small(X, sig, p, N, n)
                curve_result["small_check"].append({"n": n, "n2": n * n, "deg_rat": exact})
                if exact != n * n:
                    small_ok = False

        # non-small scalars: confirm bound at d_boundary, find exact deg_rat
        for n in range(1, N + 1):
            if n * n <= threshold:
                continue
            total_non_small += 1
            sig = sig_by_n[n]
            M = build_matrix(X, sig, d_boundary, p)
            full_rank = has_full_column_rank(M, p)
            total_checked += 1
            entry = {"n": n, "boundary_full_rank": full_rank}
            if not full_rank:
                # COUNTEREXAMPLE: extract explicit A, B from nullspace
                counterexample = {
                    "p": p, "a": a, "b": b, "r": r, "n": n,
                    "d": d_boundary, "floor_N_over_2": d_floor,
                    "contrib": d_boundary - d_floor,
                }
                # compute a null vector (A, B) coefficients
                # solve M z = 0
                null = null_vector(M, p)
                if null is not None:
                    half = d_boundary + 1
                    A = null[:half]
                    B = null[half:]
                    counterexample["A"] = A
                    counterexample["B"] = B
                curve_result["non_small"].append(entry)
                break  # counterexample found; stop this curve
            # bound holds for this scalar; refine exact deg_rat
            deg = exact_deg_rat_non_small(X, sig, p, N, d_floor)
            entry["deg_rat"] = deg
            entry["contrib"] = deg - d_floor
            if global_min_contrib is None or entry["contrib"] < global_min_contrib:
                global_min_contrib = entry["contrib"]
            curve_result["non_small"].append(entry)

        curve_result["small_ok"] = small_ok
        all_results.append(curve_result)
        if counterexample is not None:
            break

    outcome = "supports" if counterexample is None else "refutes"
    summary = {
        "curves": len(curves),
        "distinct_primes": len(distinct_primes),
        "primes": distinct_primes,
        "total_non_small_tested": total_non_small,
        "total_rank_checks": total_checked,
        "bound_confirmed": counterexample is None,
        "global_min_contrib": global_min_contrib,
        "hypothesis": "deg_rat(sigma_n) >= floor(N/2) - 2 for all non-small n",
        "outcome": outcome,
    }
    if counterexample is not None:
        summary["counterexample"] = counterexample

    result = {
        "ok": True,
        "summary": summary,
        "curves": all_results,
        "counterexample": counterexample,
    }

    # Compact JSON result on the final line (prefixed marker so trailing text is ignored).
    print("ECDLP_RESULT_JSON: " + json.dumps(result))
    # Also a human-readable short summary to stdout.
    print(json.dumps(summary, indent=2))
    return 0


def null_vector(M, p):
    """Return a non-trivial null vector z with M z = 0, or None if full column rank."""
    nrows = len(M)
    ncols = len(M[0])
    if rank_mod_p(M, p) == ncols:
        return None
    # Gauss-Jordan to reduced row echelon, read off kernel.
    # Work on augmented [M | I]? Simpler: compute RREF of M, find free column.
    A = [row[:] + [0] * ncols for row in M]  # not needed; do RREF on M with tracking
    # Build RREF and track which columns are pivot.
    M2 = [row[:] for row in M]
    pivot_col_of_row = []
    row = 0
    for col in range(ncols):
        if row >= nrows:
            break
        piv = -1
        for i in range(row, nrows):
            if M2[i][col] % p:
                piv = i
                break
        if piv == -1:
            continue
        M2[row], M2[piv] = M2[piv], M2[row]
        inv = pow(M2[row][col] % p, p - 2, p)
        if inv != 1:
            M2[row] = [(v * inv) % p for v in M2[row]]
        prow = M2[row]
        for i in range(nrows):
            if i != row:
                f = M2[i][col] % p
                if f:
                    M2[i] = [(a - f * b) % p for a, b in zip(M2[i], prow)]
        pivot_col_of_row.append(col)
        row += 1
    pivot_cols = set(pivot_col_of_row)
    free_cols = [c for c in range(ncols) if c not in pivot_cols]
    if not free_cols:
        return None
    fc = free_cols[0]
    z = [0] * ncols
    z[fc] = 1
    # For each pivot row, pivot_col = pc, row i: M2[i][pc] = 1, and
    # sum over non-pivot cols M2[i][c] z[c] + z[pc] = 0 => z[pc] = -M2[i][fc]
    for i, pc in enumerate(pivot_col_of_row):
        z[pc] = (-M2[i][fc]) % p
    return z


if __name__ == "__main__":
    sys.exit(main())

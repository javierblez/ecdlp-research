#!/usr/bin/env python3
"""
T-10209 verifier: Bivariate Coppersmith small-coordinate barrier for
prime-order curves y^2 = x^3 + a*x + b over F_p.

Pure-stdlib Python 3. Reproduces all three completion criteria:

  C1 - analytic: M_m(X,Y) lower-triangular under monomial order (2u+3v,v),
       dim D(m)=3m^2+3m+1, closed forms
       s_X(m)=m*D(m), s_Y(m)=m(4m^2+3m+1)/2, s_p(m)=m(m+1)(2m+1),
       det(M_m)=X^sX Y^sY p^sp, asymptotic HG barrier 3*alpha+2*beta<1.
  C2 - experiment: exact-integer LLL on M_2(X,Y) recovers nonzero g in Z[x,y]
       with g(x0,y0)=0 over Z on >=5 planted curves p>10^6, 38a+23b<8.
  C3 - experiment: min over E(F_p)\{O} of 3 log_p x + 2 log_p y on >=10
       random prime-order curves p in [1e3,1e5].

Prints a compact JSON object on the last stdout line.
"""

import json
import math
import random
from fractions import Fraction

# ---------------------------------------------------------------------------
# Exact rational Gram-Schmidt / LLL (de Weger style, Fraction arithmetic)
# ---------------------------------------------------------------------------

def _round_half(x: Fraction) -> int:
    return math.floor(x + Fraction(1, 2))


def gram_schmidt_from(B, Bstar, mu, norm, start):
    """Recompute Gram-Schmidt vectors for rows j >= start (rows < start fixed)."""
    m = len(B[0])
    for j in range(start, len(B)):
        bstar = [Fraction(v) for v in B[j]]
        for i in range(j):
            if norm[i] == 0:
                mu[j][i] = Fraction(0)
            else:
                num = sum(B[j][t] * Bstar[i][t] for t in range(m))
                mu[j][i] = Fraction(num, norm[i])
            for t in range(m):
                bstar[t] -= mu[j][i] * Bstar[i][t]
        norm[j] = sum(x * x for x in bstar)
        Bstar[j] = bstar


def lll_reduce(B, delta=Fraction(99, 100)):
    """Exact-integer LLL, row basis. Returns reduced rows (list of int vectors)."""
    n = len(B)
    B = [list(map(int, row)) for row in B]
    m = len(B[0])
    Bstar = [None] * n
    mu = [[Fraction(0)] * n for _ in range(n)]
    norm = [Fraction(0)] * n
    gram_schmidt_from(B, Bstar, mu, norm, 0)

    k = 1
    while k < n:
        # Size-reduce B[k] by B[k-1], B[k-2], ..., B[0]
        for j in range(k - 1, -1, -1):
            if norm[j] == 0:
                continue
            q = _round_half(mu[k][j])
            if q != 0:
                Bj = B[j]
                B[k] = [B[k][t] - q * Bj[t] for t in range(m)]
                mu[k][j] -= q
                for i in range(j):
                    mu[k][i] -= q * mu[j][i]
        # Lovasz condition
        if norm[k] == 0 or norm[k] >= (delta - mu[k][k - 1] * mu[k][k - 1]) * norm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            gram_schmidt_from(B, Bstar, mu, norm, k - 1)
            k = max(k - 1, 1)
    return B


# ---------------------------------------------------------------------------
# Shift family S_m and scaled matrix M_m(X,Y)
# ---------------------------------------------------------------------------

def shifts(m):
    """List of (i, j, k) shifts, 0<=k<=m, j in {0,1}, 0<=i<=floor((6(m-k)-3j)/2)."""
    out = []
    for k in range(m + 1):
        for j in (0, 1):
            max_i = (6 * (m - k) - 3 * j) // 2
            if max_i < 0:
                continue
            for i in range(max_i + 1):
                out.append((i, j, k))
    return out


def monomial_key(u, v):
    return (2 * u + 3 * v, v)


def all_monomials(m):
    """All x^u y^v with 2u+3v <= 6m, sorted by (2u+3v, v) ascending."""
    monos = [(u, v) for v in range(0, 2 * m + 1) for u in range(0, (6 * m - 3 * v) // 2 + 1)
             if 2 * u + 3 * v <= 6 * m]
    monos.sort(key=lambda mv: monomial_key(*mv))
    return monos


def f_pow_coeffs(k, a, b):
    """Coefficients of f(x,y)^k over Z, f = y^2 - x^3 - a x - b, as dict (u,v)->coeff."""
    # terms of f: (0,2):+1, (3,0):-1, (1,0):-a, (0,0):-b
    terms = [(0, 2, 1), (3, 0, -1), (1, 0, -a), (0, 0, -b)]
    res = {(0, 0): 1}
    for _ in range(k):
        new = {}
        for (u1, v1), c1 in res.items():
            for (u2, v2, c2) in terms:
                key = (u1 + u2, v1 + v2)
                new[key] = new.get(key, 0) + c1 * c2
        res = {k_: v_ for k_, v_ in new.items() if v_ != 0}
    return res


def shift_poly(i, j, k, a, b):
    """Coefficients of x^i y^j f^k over Z."""
    coeffs = f_pow_coeffs(k, a, b)
    return {(u + i, v + j): c for (u, v), c in coeffs.items()}


def build_matrix(m, X, Y, p, a, b):
    """Scaled coefficient matrix M_m(X,Y): rows = shifts ordered by leading monomial,
    columns = monomials ordered by (2u+3v,v); entry = coeff * X^u * Y^v * p^(m-k)."""
    monos = all_monomials(m)
    cidx = {mono: idx for idx, mono in enumerate(monos)}
    rows = []
    for (i, j, k) in shifts(m):
        poly = shift_poly(i, j, k, a, b)
        lead = max(poly.keys(), key=lambda mv: monomial_key(*mv))  # x^i y^(j+2k) is the lead monomial
        rows.append((lead, i, j, k, poly))
    rows.sort(key=lambda r: monomial_key(*r[0]))
    mat = []
    meta = []
    for (lead, i, j, k, poly) in rows:
        row = [0] * len(monos)
        for (u, v), c in poly.items():
            row[cidx[(u, v)]] = c * (X ** u) * (Y ** v) * (p ** (m - k))
        mat.append(row)
        meta.append((i, j, k, lead))
    return mat, monos, meta


def bareiss_det(mat):
    """Exact determinant via Bareiss algorithm (integer-preserving)."""
    n = len(mat)
    A = [row[:] for row in mat]
    sign = 1
    prev = 1
    for col in range(n - 1):
        # pivoting
        if A[col][col] == 0:
            piv = next((r for r in range(col + 1, n) if A[r][col] != 0), None)
            if piv is None:
                return 0
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        for r in range(col + 1, n):
            for c in range(col + 1, n):
                A[r][c] = (A[r][c] * A[col][col] - A[r][col] * A[col][c]) // prev
            A[r][col] = 0
        prev = A[col][col]
    return sign * A[n - 1][n - 1] if n > 0 else 1


# ---------------------------------------------------------------------------
# C1: dimension, triangularity, determinant identity
# ---------------------------------------------------------------------------

def check_structure(m):
    X, Y, p, a, b = 2, 3, 101, 5, 7  # values irrelevant for structure (nonzero p)
    mat, monos, meta = build_matrix(m, X, Y, p, a, b)
    D = 3 * m * m + 3 * m + 1
    ok_dim = len(mat) == D and len(monos) == D
    # lower triangular: row r nonzero only in columns <= r; diagonal nonzero
    ok_tri = True
    diag_powers = []
    for r, (i, j, k, (lu, lv)) in enumerate(meta):
        # leading monomial column must be column r (monos[r])
        if monos[r] != (lu, lv):
            ok_tri = False
            break
        for c in range(r + 1, len(monos)):
            if mat[r][c] != 0:
                ok_tri = False
                break
        if not ok_tri:
            break
        if mat[r][r] == 0:
            ok_tri = False
            break
        # diagonal entry = (lead coeff +1) * X^u * Y^v * p^(m-k)
        if mat[r][r] != (X ** lu) * (Y ** lv) * p ** (m - k):
            ok_tri = False
            break
        diag_powers.append(m - k)
    # numeric determinant identity with random X,Y,p
    import random as _rnd
    Xr, Yr, pr = _rnd.randint(2, 50), _rnd.randint(2, 50), _rnd.randint(101, 997)
    matr, monosr, metar = build_matrix(m, Xr, Yr, pr, a, b)
    det = bareiss_det(matr)
    sX = m * D
    sY = m * (4 * m * m + 3 * m + 1) // 2
    sp = m * (m + 1) * (2 * m + 1)
    expected = (Xr ** sX) * (Yr ** sY) * (pr ** sp)
    ok_det = det == expected
    return {
        "m": m,
        "D": D,
        "dim_ok": ok_dim,
        "triangular_ok": ok_tri,
        "det_ok": ok_det,
        "sX": sX,
        "sY": sY,
        "sp": sp,
        "det_value": det,
        "expected": expected,
    }


# ---------------------------------------------------------------------------
# C2: planted-root LLL recovery on m = 2
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(start):
    n = start
    while not is_prime(n):
        n += 1
    return n


def eval_poly(coeffs, x, y):
    total = 0
    for (u, v), c in coeffs.items():
        total += c * (x ** u) * (y ** v)
    return total


def lll_recover_planted(p, alpha, beta, a, x0, y0, m=2):
    """Build planted curve b = y0^2 - x0^3 - a x0 mod p, run LLL on M_m(X,Y),
    return recovered g (dict) or None, plus diagnostics."""
    b = (y0 * y0 - x0 ** 3 - a * x0) % p
    if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
        return None, {"skip": "singular"}
    X = max(1, int(p ** alpha))
    Y = max(1, int(p ** beta))
    if abs(x0) > X or abs(y0) > Y:
        return None, {"skip": "root_outside_bounds", "X": X, "Y": Y}
    mat, monos, meta = build_matrix(m, X, Y, p, a, b)
    reduced = lll_reduce(mat, delta=Fraction(99, 100))
    # take shortest vector: reconstruct polynomial from first row
    vec = reduced[0]
    coeffs = {}
    nonzero = False
    for (u, v), c in zip(monos, vec):
        scale = (X ** u) * (Y ** v)
        if c % scale != 0:
            return None, {"fail": "nonscaled_entry", "u": u, "v": v}
        cc = c // scale
        if cc != 0:
            nonzero = True
            coeffs[(u, v)] = cc
    if not nonzero:
        return None, {"fail": "zero_polynomial"}
    val = eval_poly(coeffs, x0, y0)
    return (coeffs if val == 0 else None), {
        "X": X, "Y": Y, "g(x0,y0)": val, "dim": len(monos),
        "b_norm_sq": sum(x * x for x in vec),
        "a": a, "b": b, "x0": x0, "y0": y0,
    }


# ---------------------------------------------------------------------------
# C3: empirical min over prime-order curves
# ---------------------------------------------------------------------------

def curve_order_and_points(p, a, b):
    """Return (#E, list of affine points) via Legendre symbol + square table."""
    squares = {}
    for yy in range(p):
        squares[(yy * yy) % p] = yy
    order = 1  # point at infinity
    pts = []
    for x in range(p):
        rhs = (x ** 3 + a * x + b) % p
        if rhs in squares:
            y = squares[rhs]
            if y == 0:
                order += 1
                pts.append((x, 0))
            else:
                order += 2
                pts.append((x, y))
                pts.append((x, p - y))
    return order, pts


def min_weighted_log(p, pts):
    """min over affine points with x>=1, y>=1 of 3 log_p x + 2 log_p y (integer reps)."""
    best = None
    bestpt = None
    logp = math.log(p)
    for (x, y) in pts:
        if x < 1 or y < 1:
            continue
        val = 3.0 * math.log(x) / logp + 2.0 * math.log(y) / logp
        if best is None or val < best - 1e-15:
            best = val
            bestpt = (x, y)
    return best, bestpt


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    random.seed(20261230)
    results = {"criteria": {}, "details": {}}

    # ---- C1 ----
    struct = [check_structure(m) for m in (1, 2, 3)]
    c1 = all(s["dim_ok"] and s["triangular_ok"] and s["det_ok"] for s in struct)
    results["criteria"]["C1_analytic"] = c1
    results["details"]["structure"] = struct
    results["details"]["closed_forms"] = {
        "D(m)": "3m^2+3m+1",
        "s_X(m)": "m*D(m) = 3m^3+3m^2+m",
        "s_Y(m)": "m(4m^2+3m+1)/2",
        "s_p(m)": "m(m+1)(2m+1)",
    }
    # asymptotic derivation: (sX*a + sY*b + sp)/D -> m*(3a+2b+2)/3 ; need < m
    results["details"]["asymptotic_barrier"] = "3*alpha + 2*beta < 1  (implies alpha + beta < 1/2)"

    # ---- C2 ----
    m = 2
    alpha, beta = 0.08, 0.08  # 38a+23b = 4.88 < 8  (finite-m condition (38a+23b+30)/19 < 2)
    lhs = 38 * alpha + 23 * beta
    results["details"]["finite_m_condition"] = {"alpha": alpha, "beta": beta, "38a+23b": lhs, "<8": lhs < 8}
    tried = []
    recovered = 0
    curves_used = []
    p = 1_000_000
    attempts = 0
    while recovered < 5 and attempts < 60:
        attempts += 1
        p = next_prime(p + 1)
        if p <= 1_000_000:
            continue
        a = random.randrange(1, p)
        x0 = random.randrange(1, 6)
        y0 = random.randrange(1, 6)
        g, diag = lll_recover_planted(p, alpha, beta, a, x0, y0, m=m)
        tried.append({**diag, "p": p, "recovered": g is not None})
        if g is not None:
            recovered += 1
            curves_used.append({"p": p, "a": diag["a"], "b": diag["b"], "x0": x0, "y0": y0,
                                "X": diag["X"], "Y": diag["Y"]})
    results["criteria"]["C2_lll_recovery"] = recovered >= 5
    results["details"]["lll"] = {"attempted": len(tried), "recovered": recovered,
                                 "required": 5, "curves": curves_used, "trials": tried}

    # ---- C3 ----
    mincurves = []
    random.seed(20261231)
    found = 0
    while len(mincurves) < 10:
        p = random.randint(1000, 100000)
        if not is_prime(p):
            continue
        a = random.randrange(0, p)
        b = random.randrange(0, p)
        if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
            continue
        order, pts = curve_order_and_points(p, a, b)
        if not is_prime(order):
            continue
        mval, mpt = min_weighted_log(p, pts)
        mincurves.append({"p": p, "a": a, "b": b, "r": order, "n_points": len(pts),
                          "min_3logx_2logy": mval, "argmin": mpt, "gt_1": bool(mval > 1.0)})
        if mval > 1.0:
            found += 1
    mins = [c["min_3logx_2logy"] for c in mincurves]
    c3 = all(c["gt_1"] for c in mincurves)
    results["criteria"]["C3_min_test"] = c3
    results["details"]["min_test"] = {"curves": mincurves,
                                      "count_min_gt_1": found,
                                      "total": len(mincurves),
                                      "min": min(mins), "max": max(mins),
                                      "mean": sum(mins) / len(mins)}

    results["ok"] = c1 and results["criteria"]["C2_lll_recovery"] and c3
    # Compact single-line JSON on the final stdout line (for the harness).
    print(json.dumps(results, cls=Enc, sort_keys=True))


class Enc(json.JSONEncoder):
    def default(self, o):
        if isinstance(o, Fraction):
            return float(o)
        return super().default(o)


def _json(results):
    return json.dumps(results, cls=Enc, indent=1)


if __name__ == "__main__":
    main()

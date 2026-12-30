#!/usr/bin/env python3
"""
T-10234: Semi-regular Macaulay rank and degree-4 density of symmetrized
Semaev S_4 systems over F_p.

Pure standard-library Python 3.  For each certified prime-order short
Weierstrass curve E/F_p: y^2 = x^3 + a*x + b with p in [101, 1009]:

  * compute |E(F_p)| by an exact Legendre sum and certify it is prime;
  * form S_4(x1,x2,x3,xQ) = det(Sylvester_4(S3(x1,x2,X), S3(x3,xQ,X)))
    with S3 as specified in the task;
  * interpolate the symmetric polynomial S~_4(e1,e2,e3;xQ) in the
    elementary symmetric polynomials (degrees <= 5 are interpolated, and
    the degree-5 part must vanish; the degree-4 part must have e3^4 = 1);
  * check the interpolation on fresh random triples;
  * build the homogenized Macaulay matrices M_D(G1,G2,G3), D=4..8, and
    compute their exact F_p ranks by Gaussian elimination.

The script prints a compact human-readable summary and finishes with a
single JSON object on the last stdout line.  Exit status is 0 iff every
check passes.
"""

import json
import random
import sys
import time

# ---------------------------------------------------------------------------
# Curve census.  All entries are (p, a, b, r) with r = |E(F_p)| prime.
# They were selected by an exact point-count / primality scan over
# p in [101, 1009]; the script re-certifies every entry below.
# ---------------------------------------------------------------------------
CURVES = [
    (101, 6, 9, 83),
    (103, 0, 5, 97),
    (107, 1, 4, 107),
    (109, 0, 11, 127),
    (113, 1, 9, 113),
    (127, 0, 3, 127),
    (131, 1, 9, 137),
    (997, 7, 5, 1051),
    (1009, 0, 11, 967),
]

N_TRIPLES_PER_CURVE = 4
N_RESIDUAL_PER_XQ = 50
MAX_INTERP_DEGREE = 5          # interpolate deg <= 5 and prove deg-5 part = 0
DEGREES = (4, 5, 6, 7, 8)
BASE_SEED = 0x5A17CE


# ---------------------------------------------------------------------------
# Basic finite-field and elliptic-curve utilities
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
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


def point_count(a: int, b: int, p: int) -> int:
    """Exact |E(F_p)| for y^2 = x^3 + a*x + b, via Legendre symbols."""
    affine = 0
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            affine += 1
        else:
            # Euler criterion: 1 for a quadratic residue, p-1 otherwise.
            if pow(rhs, (p - 1) // 2, p) == 1:
                affine += 2
    return affine + 1  # point at infinity


def sqrt_mod(rhs: int, p: int, square_y):
    """A square root of rhs mod p, using a precomputed square map."""
    if rhs == 0:
        return 0
    return square_y.get(rhs, None)


def curve_points(a: int, b: int, p: int):
    """Return (affine_points, x_values, square_map).

    affine_points contains both (x,y) and (x,-y) for every affine point,
    so len(affine_points) == |E(F_p)| - 1.
    """
    square_y = {}
    for y in range(p):
        square_y[y * y % p] = y
    pts = []
    xs = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sqrt_mod(rhs, p, square_y)
        if y is not None:
            pts.append((x, y))
            xs.append(x)
            if y != 0:
                pts.append((x, (-y) % p))
    return pts, xs, square_y


def point_add(P, Q, a: int, p: int):
    """Affine point addition; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


# ---------------------------------------------------------------------------
# Semaev polynomials and the 4x4 Sylvester resultant
# ---------------------------------------------------------------------------
def S3_coeffs(a: int, b: int, u: int, v: int, p: int):
    """Coefficients of S3(u,v,X) in ascending powers of X, mod p."""
    c2 = (u - v) * (u - v) % p
    c1 = (-2 * ((u + v) * ((u * v + a) % p) + 2 * b)) % p
    c0 = ((u * v - a) ** 2 - 4 * b * (u + v)) % p
    return [c0 % p, c1 % p, c2 % p]


def det4_mod(M, p: int) -> int:
    """Determinant of a 4x4 matrix over F_p (fraction-free-free Gauss)."""
    A = [row[:] for row in M]
    det = 1
    for i in range(4):
        piv = None
        for r in range(i, 4):
            if A[r][i] % p:
                piv = r
                break
        if piv is None:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = -det
        inv = pow(A[i][i] % p, p - 2, p)
        det = det * (A[i][i] % p) % p
        for r in range(i + 1, 4):
            if A[r][i] % p:
                f = A[r][i] * inv % p
                for c in range(i, 4):
                    A[r][c] = (A[r][c] - f * A[i][c]) % p
    return det % p


def S4_value(a: int, b: int, x1: int, x2: int, x3: int, xQ: int, p: int):
    """The 4x4 Sylvester determinant of S3(x1,x2,X) and S3(x3,xQ,X)."""
    f = S3_coeffs(a, b, x1, x2, p)
    g = S3_coeffs(a, b, x3, xQ, p)
    # rows: f, shifted f, g, shifted g  (ascending coefficient lists)
    rows = [f + [0], [0] + f, g + [0], [0] + g]
    return det4_mod(rows, p)


def elementary(x1: int, x2: int, x3: int, p: int):
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
    e3 = x1 * x2 % p * x3 % p
    return e1, e2, e3


def monomials_up_to_degree(d: int):
    """All exponent tuples (i,j,k) with i+j+k <= d, lex by degree."""
    out = []
    for deg in range(d + 1):
        for i in range(deg + 1):
            for j in range(deg - i + 1):
                k = deg - i - j
                out.append((i, j, k))
    return out


def eval_monomials(e1, e2, e3, monos, p: int):
    return [pow(e1, i, p) * pow(e2, j, p) % p * pow(e3, k, p) % p
            for (i, j, k) in monos]


def make_interpolation_data(p: int, xQ_blocked, seed: int, maxd: int = MAX_INTERP_DEGREE):
    """Choose `len(monos)` random triples with x1!=x2 and x3 not in xQ_blocked,
    and return (triples, monos, matrix_inverse) with an invertible matrix."""
    monos = monomials_up_to_degree(maxd)
    n = len(monos)
    rnd = random.Random(seed)
    while True:
        triples = []
        seen = set()
        attempts = 0
        while len(triples) < n and attempts < 100000:
            attempts += 1
            t = (rnd.randrange(p), rnd.randrange(p), rnd.randrange(p))
            if t[0] == t[1] or t[2] in xQ_blocked:
                continue
            if t in seen:
                continue
            seen.add(t)
            triples.append(t)
        A = [eval_monomials(*elementary(*t, p), monos, p) for t in triples]
        # Invert A by Gauss-Jordan (augmented with identity).
        aug = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
        ok = True
        for c in range(n):
            piv = None
            for r in range(c, n):
                if aug[r][c] % p:
                    piv = r
                    break
            if piv is None:
                ok = False
                break
            if piv != c:
                aug[c], aug[piv] = aug[piv], aug[c]
            inv = pow(aug[c][c] % p, p - 2, p)
            for cc in range(2 * n):
                aug[c][cc] = aug[c][cc] * inv % p
            for r in range(n):
                if r != c and aug[r][c] % p:
                    f = aug[r][c]
                    for cc in range(2 * n):
                        aug[r][cc] = (aug[r][cc] - f * aug[c][cc]) % p
        if ok:
            return triples, monos, [row[n:] for row in aug]
        # otherwise redraw with the same Random stream (deterministic retry)


def apply_inverse(inv, values, p: int):
    n = len(values)
    out = []
    for i in range(n):
        s = 0
        row = inv[i]
        for j in range(n):
            s = (s + row[j] * values[j]) % p
        out.append(s)
    return out


# ---------------------------------------------------------------------------
# Homogenized Macaulay matrices and ranks
# ---------------------------------------------------------------------------
def mons_degree(d: int):
    """Exponent tuples (i,j,k,l) in 4 variables with total degree exactly d."""
    out = []
    for i in range(d + 1):
        for j in range(d - i + 1):
            for k in range(d - i - j + 1):
                l = d - i - j - k
                out.append((i, j, k, l))
    return out


def homogenized_G(coeff4, monos_le4, p: int):
    """Return {4-exponent tuple: coeff} for G = h^4*tilde(e/h)."""
    g = {}
    for idx, (i, j, k) in enumerate(monos_le4):
        c = coeff4[idx] % p
        if c:
            g[(i, j, k, 4 - (i + j + k))] = c
    return g


def build_macaulay(G_list, D: int, p: int):
    """Build M_D with rows m*G_i (deg m = D-4) and all degree-D columns."""
    cols = mons_degree(D)
    col_index = {m: idx for idx, m in enumerate(cols)}
    row_mons = mons_degree(D - 4)
    rows = []
    for G in G_list:
        for m in row_mons:
            row = [0] * len(cols)
            for g, c in G.items():
                exp = tuple(m[t] + g[t] for t in range(4))
                j = col_index.get(exp)
                if j is not None:
                    row[j] = (row[j] + c) % p
            # strip zero rows? keep them; rank handles them
            rows.append(row)
    return rows, len(cols)


def rank_mod(matrix, p: int) -> int:
    if not matrix:
        return 0
    A = [row[:] for row in matrix]
    nrows = len(A)
    ncols = len(A[0]) if nrows else 0
    rank = 0
    for c in range(ncols):
        piv = None
        for r in range(rank, nrows):
            if A[r][c] % p:
                piv = r
                break
        if piv is None:
            continue
        if piv != rank:
            A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][c] % p, p - 2, p)
        for r in range(rank + 1, nrows):
            if A[r][c] % p:
                f = A[r][c] * inv % p
                for cc in range(c, ncols):
                    A[r][cc] = (A[r][cc] - f * A[rank][cc]) % p
        rank += 1
        if rank == nrows:
            break
    return rank


def expected_rank(D: int) -> int:
    if D <= 7:
        return 3 * ((D - 1) * (D - 2) * (D - 3) // 6)
    return 3 * (7 * 6 * 5 // 6) - 3  # 3*C(7,3) - 3 = 102


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    curve_records = []
    system_records = []
    interpolation_records = []
    residual_records = []
    relation_violations = 0
    relation_tests = 0
    total_systems = 0
    total_residual_checks = 0
    total_residual_violations = 0
    rank_violations = []
    degree5_violations = 0
    e34_violations = 0
    all_ok = True

    for ci, (p, a, b, r_expected) in enumerate(CURVES):
        # ---- certify the curve ----
        if not is_prime(p):
            all_ok = False
            curve_records.append({"p": p, "error": "p not prime"})
            continue
        if (4 * a ** 3 + 27 * b ** 2) % p == 0:
            all_ok = False
            curve_records.append({"p": p, "error": "singular curve"})
            continue
        r = point_count(a, b, p)
        if r != r_expected or not is_prime(r):
            all_ok = False
            curve_records.append({"p": p, "a": a, "b": b, "r": r,
                                  "error": "group order not prime / mismatch"})
            continue

        pts, xs, square_y = curve_points(a, b, p)
        if len(pts) != r - 1:
            all_ok = False
            curve_records.append({"p": p, "error": "point count mismatch"})
            continue

        # ---- choose 4 triples of distinct-x affine points ----
        rnd = random.Random(BASE_SEED + 1000 * ci + p)
        triples = []
        seen_triples = set()
        attempts = 0
        while len(triples) < N_TRIPLES_PER_CURVE and attempts < 100000:
            attempts += 1
            t = tuple(rnd.sample(xs, 3))
            if t in seen_triples:
                continue
            seen_triples.add(t)
            triples.append(t)
        if len(triples) < N_TRIPLES_PER_CURVE:
            all_ok = False
            curve_records.append({"p": p, "error": "could not build triples"})
            continue

        # x-coordinates used as x_Q in this curve
        xQ_used = set()
        for t in triples:
            xQ_used.update(t)

        # ---- interpolation data (shared matrix for all xQ on this curve) ----
        triples_int, monos_le5, inv_int = make_interpolation_data(
            p, xQ_used, BASE_SEED + 7919 * ci + p
        )
        monos_le4 = monomials_up_to_degree(4)
        # verify the degree-5 basis extends the degree-4 basis
        if monomials_up_to_degree(4) != monos_le5[:len(monos_le4)]:
            all_ok = False
            curve_records.append({"p": p, "error": "monomial basis ordering"})

        # ---- interpolate at every xQ and check density / residuals ----
        xq_to_coeff = {}
        for xQ in sorted(xQ_used):
            # values at the interpolation triples
            vals = [S4_value(a, b, x1, x2, x3, xQ, p)
                    for (x1, x2, x3) in triples_int]
            coeff5 = apply_inverse(inv_int, vals, p)
            if coeff5 is None:
                all_ok = False
                interpolation_records.append({"p": p, "xQ": xQ,
                                             "error": "singular interpolation"})
                continue
            # degree-5 part must vanish
            deg5_nonzero = sum(1 for i, m in enumerate(monos_le5)
                              if sum(m) == 5 and coeff5[i] % p != 0)
            if deg5_nonzero != 0:
                degree5_violations += 1
                all_ok = False
            # degree-4 coefficients (first 35 entries, since basis is degree-ordered)
            coeff4 = coeff5[:len(monos_le4)]
            e34 = coeff4[monos_le4.index((0, 0, 4))] % p
            if e34 != 1:
                e34_violations += 1
                all_ok = False
            # total degree must be exactly 4
            maxdeg = max((sum(m) for i, m in enumerate(monos_le4)
                          if coeff4[i] % p != 0), default=-1)
            if maxdeg != 4:
                all_ok = False
            xq_to_coeff[xQ] = coeff4
            interpolation_records.append({
                "p": p, "xQ": xQ, "deg5_nonzero": deg5_nonzero,
                "deg4_nonzero": sum(1 for c in coeff4 if c % p != 0),
                "max_degree": maxdeg, "e3_4": e34,
            })

            # ---- fresh residual checks on 50 random triples ----
            rnd_res = random.Random(BASE_SEED + 31337 * ci + 17 * xQ + p)
            viol = 0
            checked = 0
            attempts = 0
            while checked < N_RESIDUAL_PER_XQ and attempts < 1000000:
                attempts += 1
                t = (rnd_res.randrange(p), rnd_res.randrange(p), rnd_res.randrange(p))
                if t[0] == t[1] or t[2] == xQ:
                    continue
                e1, e2, e3 = elementary(*t, p)
                val = 0
                for c, (i, j, k) in zip(coeff4, monos_le4):
                    val = (val + c * pow(e1, i, p) * pow(e2, j, p) % p * pow(e3, k, p)) % p
                true = S4_value(a, b, t[0], t[1], t[2], xQ, p)
                checked += 1
                total_residual_checks += 1
                if val != true:
                    viol += 1
                    total_residual_violations += 1
                    all_ok = False
            residual_records.append({"p": p, "xQ": xQ, "checked": checked,
                                    "violations": viol})

        # ---- build and rank the Macaulay systems ----
        for ti, t in enumerate(triples):
            total_systems += 1
            G_list = []
            for xQ in t:
                coeff4 = xq_to_coeff[xQ]
                G_list.append(homogenized_G(coeff4, monos_le4, p))
            sys_rec = {"curve_p": p, "triple_index": ti, "x": list(t),
                       "ranks": {}, "expected": {}, "drops": {}}
            for D in DEGREES:
                rows, ncols = build_macaulay(G_list, D, p)
                rk = rank_mod(rows, p)
                exp = expected_rank(D)
                sys_rec["ranks"][D] = rk
                sys_rec["expected"][D] = exp
                sys_rec["drops"][D] = len(rows) - rk
                if rk != exp:
                    rank_violations.append({"p": p, "triple": ti, "D": D,
                                           "rank": rk, "expected": exp,
                                           "rows": len(rows)})
                    all_ok = False
            system_records.append(sys_rec)

        # ---- extra check: S4 vanishes on true 4-sum relations ----
        rnd_rel = random.Random(BASE_SEED + 555 * ci + p)
        rel_viol = 0
        rel_checked = 0
        attempts = 0
        while rel_checked < 20 and attempts < 100000:
            attempts += 1
            P1, P2, P3 = (rnd_rel.choice(pts) for _ in range(3))
            R = point_add(point_add(point_add(P1, P2, a, p), P3, a, p), None, a, p)
            # R = P1+P2+P3; negate it
            if R is None:
                continue
            Rneg = (R[0], (-R[1]) % p)
            xQ = Rneg[0]
            val = S4_value(a, b, P1[0], P2[0], P3[0], xQ, p)
            rel_checked += 1
            relation_tests += 1
            if val != 0:
                rel_viol += 1
                relation_violations += 1
                all_ok = False
        curve_records.append({
            "p": p, "a": a, "b": b, "r": r, "n_points_affine": len(pts),
            "n_triples": len(triples), "n_systems": len(triples),
            "relation_tests": rel_checked, "relation_violations": rel_viol,
            "interpolation_xQ": len(xQ_used),
        })

    elapsed = time.time() - t0
    ok = (all_ok and not rank_violations and degree5_violations == 0
          and e34_violations == 0 and total_residual_violations == 0
          and relation_violations == 0 and total_systems >= 18)

    # Human-readable summary (stdout before the final JSON line).
    print("T-10234 verification summary")
    print(f"  curves certified: {len(CURVES)}")
    print("  curve table (p, a, b, r=|E(F_p)|):")
    for rec in curve_records:
        if "error" not in rec:
            print(f"    p={rec['p']:4d}  a={rec['a']:2d}  b={rec['b']:2d}  r={rec['r']:4d}")
    print(f"  systems (curves x triples): {total_systems}")
    print(f"  xQ interpolations: {len(interpolation_records)}")
    print(f"  residual triple checks: {total_residual_checks} "
          f"(violations: {total_residual_violations})")
    print(f"  degree-5 coefficient violations: {degree5_violations}")
    print(f"  e3^4 coefficient violations: {e34_violations}")
    print(f"  true-4-sum relation tests: {relation_tests} "
          f"(violations: {relation_violations})")
    print(f"  Macaulay rank violations: {len(rank_violations)}")
    hist = {}
    for rec in system_records:
        for D, rk in rec["ranks"].items():
            hist.setdefault(D, {})
            hist[D][rk] = hist[D].get(rk, 0) + 1
    print("  rank histogram by D (rank: number of systems):")
    for D in DEGREES:
        parts = ", ".join(f"{rk}:{hist[D][rk]}" for rk in sorted(hist[D]))
        print(f"    D={D}: {parts}")
    for rec in curve_records:
        if "error" in rec:
            print("  CURVE ERROR:", rec)
    if rank_violations:
        print("  first rank violations:", rank_violations[:5])
    print(f"  elapsed seconds: {elapsed:.2f}")
    print("  all expected ranks (3,12,30,60,102) matched:"
          + (" yes" if not rank_violations else " no"))

    # The final stdout line is the machine-readable result required by the
    # reproduction protocol.
    print(json.dumps({"ok": bool(ok)}, separators=(",", ":")))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

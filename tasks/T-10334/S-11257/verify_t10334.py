#!/usr/bin/env python3
"""
T-10334: Extend the symmetrized Semaev S_4 Macaulay-rank sweep to
degrees D = 9, 10, 11, 12.

Pure standard-library Python 3, deterministic, no external packages.

For the six certified prime-order short-Weierstrass curves
E/F_p : y^2 = x^3 + a*x + b from the verified T-10234/S-11213 baseline:

  (101, 6, 9, 83), (103, 0, 5, 97), (107, 1, 4, 107),
  (109, 0, 11, 127), (113, 1, 9, 113), (127, 0, 3, 127),

and three distinct-x Q-triples per curve (18 systems total), the script

  * re-certifies p prime, nonsingularity, exact group order r = |E(F_p)|,
    and primality of r by an exact Legendre-sum point count;
  * interpolates the symmetric S_4 polynomial
        tilde_S_4(e1,e2,e3; x_Q) in the elementary symmetric polynomials
    on all monomials of total degree <= 5 (56 monomials), requires the
    degree-5 part to vanish, total degree exactly 4, and e3^4 coefficient 1,
    and checks 50 fresh random triples per x_Q;
  * homogenizes G_i(e1,e2,e3,h) = h^4 tilde_S_4(e1/h,e2/h,e3/h; x_Qi)
    to homogeneous degree 4 in four variables;
  * builds the exact Macaulay matrices M_D(G_1,G_2,G_3) over F_p for
    D in {8, 9, 10, 11, 12} and computes exact F_p ranks by sparse
    forward Gaussian elimination;
  * compares the D = 9..12 ranks with the semi-regular complete-intersection
    (Koszul) prediction
        R(D) = 3*C(D-1,3) - 3*C(D-5,3) + C(D-9,3),
    i.e. 156, 222, 300, 391, where the final +1 is the degree-12 second
    Koszul syzygy removing one dependency among the Koszul multiples.

The final stdout line is ECDLP_RESULT_JSON: {...} with "ok" true iff all
certification, interpolation, residual, and rank checks pass.
"""

import json
import random
import sys
import time

# Six verified prime-order curves: (p, a, b, r = |E(F_p)|)
CURVES = [
    (101, 6, 9, 83),
    (103, 0, 5, 97),
    (107, 1, 4, 107),
    (109, 0, 11, 127),
    (113, 1, 9, 113),
    (127, 0, 3, 127),
]

N_TRIPLES_PER_CURVE = 3
N_RESIDUAL_PER_XQ = 50
DEGREES = (8, 9, 10, 11, 12)
TARGET_DEGREES = (9, 10, 11, 12)
BASE_SEED = 0x10334


# ---------------------------------------------------------------------------
# Finite-field and elliptic-curve utilities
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
    """Exact |E(F_p)| via Legendre symbols."""
    affine = 0
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            affine += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            affine += 2
    return affine + 1


def curve_points(a: int, b: int, p: int):
    """Affine points, distinct affine x-coordinates, and a square-root map."""
    square_y = {}
    for y in range(p):
        square_y[y * y % p] = y
    xs = []
    pts = []
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            xs.append(x)
            pts.append((x, 0))
        elif rhs in square_y:
            y = square_y[rhs]
            xs.append(x)
            pts.append((x, y))
            pts.append((x, (-y) % p))
    return pts, xs, square_y


# ---------------------------------------------------------------------------
# S_3 and the 4x4 Sylvester resultant S_4
# ---------------------------------------------------------------------------
def S3_coeffs(a: int, b: int, u: int, v: int, p: int):
    """Ascending coefficients of S_3(u,v,X) mod p."""
    c2 = (u - v) * (u - v) % p
    c1 = (-2 * ((u + v) * ((u * v + a) % p) + 2 * b)) % p
    c0 = ((u * v - a) ** 2 - 4 * b * (u + v)) % p
    return [c0 % p, c1 % p, c2 % p]


def det4_mod(M, p: int) -> int:
    """Determinant of a 4x4 matrix over F_p by Gaussian elimination."""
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
            det = (-det) % p
        pv = A[i][i] % p
        det = det * pv % p
        inv = pow(pv, p - 2, p)
        for r in range(i + 1, 4):
            if A[r][i] % p:
                f = A[r][i] * inv % p
                for c in range(i, 4):
                    A[r][c] = (A[r][c] - f * A[i][c]) % p
    return det % p


def S4_value(a: int, b: int, x1: int, x2: int, x3: int, xQ: int, p: int) -> int:
    """Res_X(S_3(x1,x2,X), S_3(x3,xQ,X)) via the 4x4 Sylvester determinant."""
    f = S3_coeffs(a, b, x1, x2, p)
    g = S3_coeffs(a, b, x3, xQ, p)
    rows = [f + [0], [0] + f, g + [0], [0] + g]
    return det4_mod(rows, p)


def elementary(x1: int, x2: int, x3: int, p: int):
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
    e3 = x1 * x2 % p * x3 % p
    return e1, e2, e3


# ---------------------------------------------------------------------------
# Interpolation of tilde_S_4(e1,e2,e3; x_Q) on total degree <= 5
# ---------------------------------------------------------------------------
def monomials_up_to_degree(d: int):
    out = []
    for deg in range(d + 1):
        for i in range(deg + 1):
            for j in range(deg - i + 1):
                out.append((i, j, deg - i - j))
    return out


def eval_monomials(e1: int, e2: int, e3: int, monos, p: int):
    return [pow(e1, i, p) * pow(e2, j, p) % p * pow(e3, k, p) % p
            for (i, j, k) in monos]


def make_interpolation_data(p: int, xQ_blocked, seed: int, maxd: int = 5):
    """Choose len(monos) triples with x1!=x2 and x3 not in xQ_blocked.

    The 56 x 56 evaluation matrix is inverted by Gauss-Jordan over F_p.
    """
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
            if t[0] == t[1] or t[2] in xQ_blocked or t in seen:
                continue
            seen.add(t)
            triples.append(t)
        A = [eval_monomials(*elementary(*t, p), monos, p) for t in triples]
        aug = [A[i][:] + [1 if i == j else 0 for j in range(n)]
               for i in range(n)]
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
            rowc = aug[c]
            for cc in range(2 * n):
                rowc[cc] = rowc[cc] * inv % p
            for r in range(n):
                if r != c and aug[r][c] % p:
                    f = aug[r][c]
                    rowr = aug[r]
                    for cc in range(2 * n):
                        rowr[cc] = (rowr[cc] - f * rowc[cc]) % p
        if ok:
            return triples, monos, [row[n:] for row in aug]


def apply_inverse(inv, values, p: int):
    n = len(values)
    out = []
    for i in range(n):
        row = inv[i]
        s = 0
        for j in range(n):
            s = (s + row[j] * values[j]) % p
        out.append(s)
    return out


# ---------------------------------------------------------------------------
# Homogenization and Macaulay matrices
# ---------------------------------------------------------------------------
def mons_degree(d: int):
    """Exponent tuples (i,j,k,l) of total degree d in four variables."""
    out = []
    for i in range(d + 1):
        for j in range(d - i + 1):
            for k in range(d - i - j + 1):
                l = d - i - j - k
                out.append((i, j, k, l))
    return out


def homogenized_G(coeff4, monos_le4, p: int):
    """G = h^4 * tilde_S_4(e1/h,e2/h,e3/h; x_Q), as {exp4: coeff}."""
    g = {}
    for c, (i, j, k) in zip(coeff4, monos_le4):
        c = c % p
        if c:
            g[(i, j, k, 4 - (i + j + k))] = c
    return g


def build_macaulay_sparse(G_list, D: int, p: int):
    """Sparse rows of M_D: rows m*G_i (deg m = D-4), degree-D columns."""
    cols = mons_degree(D)
    # Order columns by ascending e3 exponent (k), then e1, e2, h: with all
    # G_i monic of degree 4 in e3, this keeps the sparse forward elimination
    # noticeably sparser than the lexicographic order.
    cols.sort(key=lambda m: (m[2], m[0], m[1], m[3]))
    col_index = {m: idx for idx, m in enumerate(cols)}
    row_mons = mons_degree(D - 4)
    rows = []
    for G in G_list:
        for m in row_mons:
            row = {}
            m0, m1, m2, m3 = m
            for (gi, gj, gk, gl), c in G.items():
                exp = (m0 + gi, m1 + gj, m2 + gk, m3 + gl)
                j = col_index[exp]
                nv = (row.get(j, 0) + c) % p
                if nv:
                    row[j] = nv
                else:
                    row.pop(j, None)
            rows.append(row)
    return rows, len(cols)


def rank_mod_sparse(rows, ncols: int, p: int) -> int:
    """Exact F_p rank by sparse forward Gaussian elimination."""
    mats = [dict(r) for r in rows]
    nrows = len(mats)
    rr = 0
    for c in range(ncols):
        piv = -1
        for i in range(rr, nrows):
            if c in mats[i]:
                piv = i
                break
        if piv < 0:
            continue
        if piv != rr:
            mats[rr], mats[piv] = mats[piv], mats[rr]
        rp = mats[rr]
        inv = pow(rp[c], p - 2, p)
        if inv != 1:
            rp = {k: (v * inv) % p for k, v in rp.items()}
            mats[rr] = rp
        for i in range(rr + 1, nrows):
            ri = mats[i]
            fc = ri.get(c)
            if fc:
                for k, v in rp.items():
                    nv = (ri.get(k, 0) - fc * v) % p
                    if nv:
                        ri[k] = nv
                    else:
                        ri.pop(k, None)
                ri.pop(c, None)
        rr += 1
        if rr == nrows:
            break
    return rr


def comb3(n: int) -> int:
    """C(n,3) with C(n,3)=0 for n<3."""
    if n < 3:
        return 0
    return n * (n - 1) * (n - 2) // 6


def expected_rank(D: int) -> int:
    """Semi-regular complete-intersection (Koszul) rank at degree D.

    Hilbert series numerator of 3 quartics is (1-t^4)^3, hence the ideal
    dimension at degree D is 3*C(D-1,3) - 3*C(D-5,3) + C(D-9,3).
    """
    return 3 * comb3(D - 1) - 3 * comb3(D - 5) + comb3(D - 9)


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    curve_records = []
    system_records = []
    interpolation_records = []
    residual_records = []
    rank_violations = []
    interpolation_violations = 0
    residual_violations = 0
    degree5_violations = 0
    e34_violations = 0
    total_systems = 0
    all_ok = True

    monos_le4 = monomials_up_to_degree(4)
    monos_le5 = monomials_up_to_degree(5)

    for ci, (p, a, b, r_expected) in enumerate(CURVES):
        if not is_prime(p) or (4 * a ** 3 + 27 * b ** 2) % p == 0:
            all_ok = False
            curve_records.append({"p": p, "error": "bad prime or singular"})
            continue
        r = point_count(a, b, p)
        if r != r_expected or not is_prime(r):
            all_ok = False
            curve_records.append({"p": p, "r": r, "error": "order mismatch"})
            continue
        pts, xs, _ = curve_points(a, b, p)
        if len(pts) != r - 1:
            all_ok = False
            curve_records.append({"p": p, "error": "point set mismatch"})
            continue

        # Three triples of distinct-x affine points; use nine distinct x-values
        # per curve so all 54 interpolation points are distinct.
        rnd = random.Random(BASE_SEED + 1000 * ci + p)
        chosen = rnd.sample(xs, 3 * N_TRIPLES_PER_CURVE)
        triples = [tuple(chosen[3 * ti:3 * ti + 3])
                   for ti in range(N_TRIPLES_PER_CURVE)]
        xQ_used = set(chosen)

        triples_int, monos_int, inv_int = make_interpolation_data(
            p, xQ_used, BASE_SEED + 7919 * ci + p, 5
        )
        if monos_int != monos_le5:
            all_ok = False
            curve_records.append({"p": p, "error": "monomial basis mismatch"})

        xq_to_coeff = {}
        for xQ in sorted(xQ_used):
            vals = [S4_value(a, b, x1, x2, x3, xQ, p)
                    for (x1, x2, x3) in triples_int]
            coeff5 = apply_inverse(inv_int, vals, p)

            deg5_nonzero = sum(1 for i, m in enumerate(monos_le5)
                               if sum(m) == 5 and coeff5[i] % p != 0)
            if deg5_nonzero:
                degree5_violations += 1
                interpolation_violations += 1
                all_ok = False
            coeff4 = coeff5[:len(monos_le4)]
            e34 = coeff4[monos_le4.index((0, 0, 4))] % p
            if e34 != 1:
                e34_violations += 1
                interpolation_violations += 1
                all_ok = False
            maxdeg = max((sum(m) for i, m in enumerate(monos_le4)
                          if coeff4[i] % p != 0), default=-1)
            if maxdeg != 4:
                interpolation_violations += 1
                all_ok = False
            xq_to_coeff[xQ] = coeff4
            interpolation_records.append({
                "p": p, "xQ": xQ, "deg5_nonzero": deg5_nonzero,
                "deg4_nonzero": sum(1 for c in coeff4 if c % p != 0),
                "max_degree": maxdeg, "e3_4": e34,
            })

            # 50 fresh residual checks per x_Q.
            rnd_res = random.Random(BASE_SEED + 31337 * ci + 17 * xQ + p)
            checked = 0
            viol = 0
            attempts = 0
            while checked < N_RESIDUAL_PER_XQ and attempts < 100000:
                attempts += 1
                t = (rnd_res.randrange(p), rnd_res.randrange(p),
                     rnd_res.randrange(p))
                if t[0] == t[1] or t[2] == xQ:
                    continue
                e1, e2, e3 = elementary(*t, p)
                val = 0
                for c, (i, j, k) in zip(coeff4, monos_le4):
                    if c:
                        val = (val + c * pow(e1, i, p) % p
                               * pow(e2, j, p) % p
                               * pow(e3, k, p)) % p
                true = S4_value(a, b, t[0], t[1], t[2], xQ, p)
                checked += 1
                if val != true:
                    viol += 1
                    residual_violations += 1
                    all_ok = False
            residual_records.append({"p": p, "xQ": xQ, "checked": checked,
                                     "violations": viol})

        # Build and rank the 18 systems at D = 8..12.
        for ti, tri in enumerate(triples):
            total_systems += 1
            G_list = [homogenized_G(xq_to_coeff[xQ], monos_le4, p)
                      for xQ in tri]
            sys_rec = {
                "curve_p": p, "triple_index": ti, "xQ": list(tri),
                "ranks": {}, "expected": {}, "rows": {}, "cols": {},
                "kernel_dim": {}, "rank_ok": {},
            }
            for D in DEGREES:
                rows, ncols = build_macaulay_sparse(G_list, D, p)
                rk = rank_mod_sparse(rows, ncols, p)
                exp = expected_rank(D)
                nrows = len(rows)
                ok_D = (rk == exp)
                sys_rec["ranks"][str(D)] = rk
                sys_rec["expected"][str(D)] = exp
                sys_rec["rows"][str(D)] = nrows
                sys_rec["cols"][str(D)] = ncols
                sys_rec["kernel_dim"][str(D)] = nrows - rk
                sys_rec["rank_ok"][str(D)] = ok_D
                if not ok_D:
                    rank_violations.append({
                        "p": p, "triple_index": ti, "D": D,
                        "rank": rk, "expected": exp, "rows": nrows,
                    })
                    all_ok = False
            system_records.append(sys_rec)

        curve_records.append({
            "p": p, "a": a, "b": b, "r": r,
            "points_affine": len(pts), "x_count": len(xs),
            "triples": [list(t) for t in triples],
        })

    elapsed = time.time() - t0
    ok = (all_ok and not rank_violations and total_systems == 18)
    conclusion = "supports" if ok else "refutes"

    # Rank histograms for D = 9..12.
    hist = {}
    for rec in system_records:
        for D in TARGET_DEGREES:
            hist.setdefault(str(D), {})
            rk = rec["ranks"][str(D)]
            hist[str(D)][str(rk)] = hist[str(D)].get(str(rk), 0) + 1

    results = {
        "ok": bool(ok),
        "conclusion": conclusion,
        "systems": total_systems,
        "degrees": list(DEGREES),
        "target_degrees": list(TARGET_DEGREES),
        "expected_ranks": {str(D): expected_rank(D) for D in DEGREES},
        "rank_histograms": hist,
        "rank_violations": rank_violations,
        "interpolation_violations": interpolation_violations,
        "degree5_violations": degree5_violations,
        "e34_violations": e34_violations,
        "residual_violations": residual_violations,
        "residual_checks": len(residual_records) * N_RESIDUAL_PER_XQ,
        "curves": curve_records,
        "systems_detail": system_records,
        "elapsed_s": round(elapsed, 3),
    }

    print("T-10334 verification summary")
    print("  certified curves (p,a,b,r):",
          [(rec["p"], rec["a"], rec["b"], rec["r"]) for rec in curve_records])
    print("  systems:", total_systems)
    print("  unique x_Q interpolated:", len(interpolation_records))
    print("  residual checks:", results["residual_checks"],
          "violations:", residual_violations)
    print("  interpolation violations:", interpolation_violations,
          "degree5:", degree5_violations, "e3^4:", e34_violations)
    print("  expected ranks:", results["expected_ranks"])
    for D in TARGET_DEGREES:
        print(f"  D={D}: histogram {hist[str(D)]}")
    print("  rank violations:", len(rank_violations))
    if rank_violations:
        print("  first violations:", rank_violations[:5])
    print(f"  elapsed seconds: {elapsed:.2f}")
    print("  conclusion:", conclusion)

    # Machine-readable last line for sandbox reproduction.
    print("ECDLP_RESULT_JSON: " + json.dumps(
        {"ok": bool(ok), "conclusion": conclusion,
         "systems": total_systems,
         "expected_ranks": results["expected_ranks"],
         "rank_histograms": hist,
         "rank_violations": len(rank_violations),
         "residual_violations": residual_violations,
         "elapsed_s": results["elapsed_s"]},
        separators=(",", ":")))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""
T-10335: Probe special j=0 (a=0) prime-order curves for S_4 syzygy drops.

Pure standard-library Python 3, deterministic, runs in seconds.

Method (matches the verified T-10334/S-11257 baseline, restricted to D=4..8):

  For each certified prime-order j=0 curve E/F_p : y^2 = x^3 + b with
  distinct prime p in [101, 1009] (re-certified at runtime), and for three
  x_Q triples per curve (18 systems with 6 curves):

    * interpolate the symmetric S_4 compression
          tilde_S_4(e1, e2, e3; x_Q) = Res_X(S_3(x1,x2,X), S_3(x3,x_Q,X))
      exactly on all monomials of total degree <= 4 in (e1, e2, e3)
      (interpolation on degree <= 5 with the degree-5 part required to
      vanish), requiring total degree exactly 4 and e3^4 coefficient 1;
    * residual-check the interpolation against the 4x4 Sylvester resultant
      on 50 fresh random triples per x_Q;
    * homogenize G_i(e1, e2, e3, h) = h^4 * tilde_S_4(e1/h, e2/h, e3/h; x_Qi)
      to homogeneous degree 4 in four variables;
    * build the exact Macaulay matrix M_D(G_1, G_2, G_3) over F_p for
      D in {4, 5, 6, 7, 8} (rows m*G_i, deg m = D-4; columns the degree-D
      monomials in e1, e2, e3, h) and compute the exact F_p rank;
    * compare with the semi-regular Koszul prediction
          R(D) = 3*C(D-1,3) - 3*C(D-5,3) + C(D-9,3)
      i.e. (3, 12, 30, 60, 102) for D = 4..8.

Any rank drop relative to (3, 12, 30, 60, 102) is a curve-induced syzygy
finding on the j=0 curve. The final stdout line is
ECDLP_RESULT_JSON: {...} with "ok" true iff all checks pass with no drops.
"""

import json
import random
import sys
import time

# Candidate certified prime-order j=0 curves (p, a=0, b, r = #E(F_p)),
# distinct primes spread across [101, 1009]. Re-certified at runtime.
CURVES = [
    (103, 0, 5, 97),
    (139, 0, 2, 163),
    (241, 0, 13, 211),
    (577, 0, 7, 613),
    (853, 0, 11, 877),
    (991, 0, 7, 1009),
]

N_TRIPLES_PER_CURVE = 3          # 3 systems per curve (3 x_Q values each)
N_RESIDUAL_PER_XQ = 50
DEGREES = (4, 5, 6, 7, 8)
EXPECTED = {4: 3, 5: 12, 6: 30, 7: 60, 8: 102}
BASE_SEED = 0x10335


# ---------------------------------------------------------------------------
# Finite-field and elliptic-curve utilities
# ---------------------------------------------------------------------------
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


def point_count(a, b, p):
    """Exact |E(F_p)| by a Legendre-symbol census over all x."""
    affine = 0
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        if rhs == 0:
            affine += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            affine += 2
    return affine + 1


def curve_points(a, b, p):
    """Affine points and distinct affine x-coordinates of E: y^2 = x^3 + ax + b."""
    square_y = {}
    for y in range(p):
        square_y[y * y % p] = y
    xs, pts = [], []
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
    return pts, xs


# ---------------------------------------------------------------------------
# S_3 and its 4x4 Sylvester resultant S_4
# ---------------------------------------------------------------------------
def S3_coeffs(a, b, u, v, p):
    """Ascending coefficients of S_3(u, v, X) mod p (verified T-9616 form)."""
    c2 = (u - v) * (u - v) % p
    c1 = (-2 * ((u + v) * ((u * v + a) % p) + 2 * b)) % p
    c0 = ((u * v - a) ** 2 - 4 * b * (u + v)) % p
    return [c0 % p, c1 % p, c2 % p]


def S4_value(a, b, x1, x2, x3, xQ, p):
    """Res_X(S_3(x1,x2,X), S_3(x3,x_Q,X)) via the 4x4 Sylvester determinant."""
    f = S3_coeffs(a, b, x1, x2, p)
    g = S3_coeffs(a, b, x3, xQ, p)
    M = [[f[2], f[1], f[0], 0],
         [0, f[2], f[1], f[0]],
         [g[2], g[1], g[0], 0],
         [0, g[2], g[1], g[0]]]
    det = 1
    A = [row[:] for row in M]
    for i in range(4):
        piv = None
        for rr in range(i, 4):
            if A[rr][i] % p:
                piv = rr
                break
        if piv is None:
            return 0
        if piv != i:
            A[i], A[piv] = A[piv], A[i]
            det = (-det) % p
        pv = A[i][i] % p
        det = det * pv % p
        inv = pow(pv, p - 2, p)
        for rr in range(i + 1, 4):
            if A[rr][i] % p:
                fac = A[rr][i] * inv % p
                for c in range(i, 4):
                    A[rr][c] = (A[rr][c] - fac * A[i][c]) % p
    return det % p


def elementary(x1, x2, x3, p):
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
    e3 = x1 * x2 % p * x3 % p
    return e1, e2, e3


# ---------------------------------------------------------------------------
# Interpolation of tilde_S_4(e1, e2, e3; x_Q) on total degree <= 5
# ---------------------------------------------------------------------------
def monomials_upto(d):
    out = []
    for deg in range(d + 1):
        for i in range(deg + 1):
            for j in range(deg - i + 1):
                out.append((i, j, deg - i - j))
    return out


def eval_monomials(e1, e2, e3, monos, p):
    return [pow(e1, i, p) * pow(e2, j, p) % p * pow(e3, k, p) % p
            for (i, j, k) in monos]


def make_interpolation_data(p, xQ_blocked, seed, maxd=5):
    """Choose 56 triples (x1!=x2, x3 not a blocked x_Q); invert 56x56 over F_p."""
    monos = monomials_upto(maxd)
    n = len(monos)
    rnd = random.Random(seed)
    while True:
        triples, seen = [], set()
        attempts = 0
        while len(triples) < n and attempts < 200000:
            attempts += 1
            t = (rnd.randrange(p), rnd.randrange(p), rnd.randrange(p))
            if t[0] == t[1] or t[2] in xQ_blocked or t in seen:
                continue
            seen.add(t)
            triples.append(t)
        A = [eval_monomials(*elementary(*t, p), monos, p) for t in triples]
        aug = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
        ok = True
        for c in range(n):
            piv = None
            for rr in range(c, n):
                if aug[rr][c] % p:
                    piv = rr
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
            for rr in range(n):
                if rr != c and aug[rr][c] % p:
                    fac = aug[rr][c]
                    rowr = aug[rr]
                    for cc in range(2 * n):
                        rowr[cc] = (rowr[cc] - fac * rowc[cc]) % p
        if ok:
            return triples, monos, [row[n:] for row in aug]


def apply_inverse(inv, values, p):
    out = []
    for i in range(len(values)):
        row = inv[i]
        s = 0
        for j in range(len(values)):
            s = (s + row[j] * values[j]) % p
        out.append(s)
    return out


# ---------------------------------------------------------------------------
# Homogenization and Macaulay matrices
# ---------------------------------------------------------------------------
def mons_degree(d):
    out = []
    for i in range(d + 1):
        for j in range(d - i + 1):
            for k in range(d - i - j + 1):
                l = d - i - j - k
                out.append((i, j, k, l))
    return out


def homogenized_G(coeff4, monos_le4, p):
    """G = h^4 * tilde_S_4(e1/h, e2/h, e3/h; x_Q), {exp4: coeff}."""
    g = {}
    for c, (i, j, k) in zip(coeff4, monos_le4):
        c = c % p
        if c:
            g[(i, j, k, 4 - (i + j + k))] = c
    return g


def build_macaulay_sparse(G_list, D, p):
    """Sparse rows of M_D: rows m*G_i (deg m = D-4), degree-D columns."""
    cols = mons_degree(D)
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


def rank_mod_sparse(rows, ncols, p):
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


def comb3(n):
    return n * (n - 1) * (n - 2) // 6 if n >= 3 else 0


def expected_rank(D):
    return 3 * comb3(D - 1) - 3 * comb3(D - 5) + comb3(D - 9)


# ---------------------------------------------------------------------------
# Main experiment
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    curve_records, system_records, interpolation_records, residual_records = [], [], [], []
    rank_violations = []
    interpolation_violations = residual_violations = degree5_violations = e34_violations = 0
    total_systems = 0
    all_ok = True

    monos_le5 = monomials_upto(5)
    monos_le4 = monomials_upto(4)
    e34_index = monos_le4.index((0, 0, 4))

    for ci, (p, a, b, r_expected) in enumerate(CURVES):
        if not is_prime(p) or a != 0 or (27 * b * b) % p == 0:
            all_ok = False
            curve_records.append({"p": p, "error": "bad prime or singular"})
            continue
        r = point_count(a, b, p)
        if not is_prime(r):
            all_ok = False
            curve_records.append({"p": p, "r": r, "error": "order not prime"})
            continue
        pts, xs = curve_points(a, b, p)
        if len(pts) != r - 1:
            all_ok = False
            curve_records.append({"p": p, "error": "point set mismatch"})
            continue

        # Nine distinct x-values per curve: three x_Q triples.
        rnd = random.Random(BASE_SEED + 1000 * ci + p)
        chosen = rnd.sample(xs, 3 * N_TRIPLES_PER_CURVE)
        triples = [tuple(chosen[3 * ti:3 * ti + 3]) for ti in range(N_TRIPLES_PER_CURVE)]
        xQ_used = set(chosen)

        triples_int, monos_int, inv_int = make_interpolation_data(p, xQ_used,
                                                                  BASE_SEED + 7919 * ci + p, 5)
        if monos_int != monos_le5:
            all_ok = False
            curve_records.append({"p": p, "error": "monomial basis mismatch"})
            continue

        xq_to_coeff = {}
        for xQ in sorted(xQ_used):
            vals = [S4_value(a, b, x1, x2, x3, xQ, p) for (x1, x2, x3) in triples_int]
            coeff5 = apply_inverse(inv_int, vals, p)

            deg5_nonzero = sum(1 for c, m in zip(coeff5, monos_le5)
                               if sum(m) == 5 and c % p != 0)
            if deg5_nonzero:
                degree5_violations += 1
                interpolation_violations += 1
                all_ok = False
            coeff4 = coeff5[:len(monos_le4)]
            e34 = coeff4[e34_index] % p
            if e34 != 1:
                e34_violations += 1
                interpolation_violations += 1
                all_ok = False
            maxdeg = max((sum(m) for c, m in zip(coeff4, monos_le4) if c % p != 0),
                         default=-1)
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
            checked = viol = 0
            attempts = 0
            while checked < N_RESIDUAL_PER_XQ and attempts < 200000:
                attempts += 1
                tt = (rnd_res.randrange(p), rnd_res.randrange(p), rnd_res.randrange(p))
                if tt[0] == tt[1] or tt[2] == xQ:
                    continue
                e1, e2, e3 = elementary(*tt, p)
                val = 0
                for c, (i, j, k) in zip(coeff4, monos_le4):
                    if c:
                        val = (val + c * pow(e1, i, p) % p * pow(e2, j, p) % p
                               * pow(e3, k, p)) % p
                true = S4_value(a, b, tt[0], tt[1], tt[2], xQ, p)
                checked += 1
                if val != true:
                    viol += 1
                    residual_violations += 1
                    all_ok = False
            residual_records.append({"p": p, "xQ": xQ, "checked": checked,
                                     "violations": viol})

        # Build and rank the systems at D = 4..8.
        for ti, tri in enumerate(triples):
            total_systems += 1
            G_list = [homogenized_G(xq_to_coeff[xQ], monos_le4, p) for xQ in tri]
            sys_rec = {"curve_p": p, "triple_index": ti, "xQ": list(tri),
                       "ranks": {}, "expected": {}, "rank_ok": {}}
            for D in DEGREES:
                rows, ncols = build_macaulay_sparse(G_list, D, p)
                rk = rank_mod_sparse(rows, ncols, p)
                exp = EXPECTED[D]
                ok_D = (rk == exp)
                sys_rec["ranks"][str(D)] = rk
                sys_rec["expected"][str(D)] = exp
                sys_rec["rank_ok"][str(D)] = ok_D
                if not ok_D:
                    rank_violations.append({"p": p, "triple_index": ti, "D": D,
                                            "rank": rk, "expected": exp})
                    all_ok = False
            system_records.append(sys_rec)

        curve_records.append({"p": p, "a": a, "b": b, "r": r,
                              "points_affine": len(pts),
                              "triples": [list(t) for t in triples]})

    elapsed = time.time() - t0
    drops = [v for v in rank_violations]
    ok = bool(all_ok and not rank_violations and total_systems ==
              N_TRIPLES_PER_CURVE * len(CURVES) and len(curve_records) >= 4)
    conclusion = "completed" if ok else "refutes"

    # Rank histogram.
    hist = {}
    for rec in system_records:
        for D in DEGREES:
            hist.setdefault(str(D), {})
            rk = rec["ranks"][str(D)]
            hist[str(D)][str(rk)] = hist[str(D)].get(str(rk), 0) + 1

    results = {
        "ok": bool(ok),
        "conclusion": conclusion,
        "task": "T-10335",
        "curves_used": curve_records,
        "n_curves": len(curve_records),
        "systems": total_systems,
        "degrees": list(DEGREES),
        "expected_ranks": {str(D): EXPECTED[D] for D in DEGREES},
        "rank_histograms": hist,
        "rank_violations": drops,
        "interpolation_violations": interpolation_violations,
        "degree5_violations": degree5_violations,
        "e34_violations": e34_violations,
        "residual_violations": residual_violations,
        "residual_checks": len(residual_records) * N_RESIDUAL_PER_XQ,
        "curves": curve_records,
        "systems_detail": system_records,
        "elapsed_s": round(elapsed, 3),
        "syzygy_drops_found": len(drops) > 0,
    }

    print("T-10335 verification summary")
    print("  certified j=0 curves (p, a, b, r):",
          [(rec.get("p"), rec.get("a"), rec.get("b"), rec.get("r"))
           for rec in curve_records])
    print("  systems:", total_systems, "degrees:", list(DEGREES))
    print("  expected ranks:", EXPECTED)
    print("  rank histograms:", hist)
    print("  rank violations:", drops)
    print("  interpolation violations:", interpolation_violations,
          "(deg5:", degree5_violations, " e3^4:", e34_violations, ")")
    print("  residual checks:", results["residual_checks"],
          "violations:", residual_violations)
    print("  syzygy drops found:", len(drops))
    print("  elapsed: %.3fs" % elapsed)
    print("ECDLP_RESULT_JSON:", json.dumps(results))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
T-10383: Extend the symmetrized S_4 Macaulay-rank sweep to D = 13, 14, 15, 16.

Pure standard-library, deterministic Python 3 verifier.

For the six certified prime-order short-Weierstrass curves and the 18
distinct-x Q-triples from T-10334 / S-11257, this script:

  * certifies p prime, nonsingular curve, exact group order r via Legendre
    point count, primality of r, and that all 54 x_Q coordinates are valid
    affine x-coordinates on the curve;
  * interpolates the symmetric S_4 polynomial tilde_S_4(e1,e2,e3; x_Q) on
    total degree <= 5 from the 4x4 Sylvester resultant of S_3, checks the
    degree-5 part is zero, total degree exactly 4, e3^4 coefficient 1, and
    performs deterministic residual checks;
  * homogenizes G_i(e1,e2,e3,h) = h^4 tilde_S_4(e1/h,e2/h,e3/h; x_Qi);
  * constructs the exact homogeneous Macaulay matrices M_D(G_1,G_2,G_3)
    over F_p for D in {13,14,15,16} and computes exact ranks by deterministic
    sparse-forward Gaussian elimination (stopping early only after reaching
    the Koszul upper bound);
  * compares ranks to the complete-intersection / Koszul prediction
        rank(D) = 3*C(D-1,3) - 3*C(D-5,3) + C(D-9,3)
    i.e. 496, 616, 752, 905, and verifies the quotient dimension
        C(D+3,3) - rank(D) = 64
    on every one of the 18 systems.
"""

import json
import os
import random
import sys
import time

CURVES = [
    {
        "p": 101, "a": 6, "b": 9, "r": 83,
        "triples": [[79, 87, 41], [55, 32, 4], [47, 59, 9]],
    },
    {
        "p": 103, "a": 0, "b": 5, "r": 97,
        "triples": [[67, 52, 11], [9, 6, 76], [87, 23, 70]],
    },
    {
        "p": 107, "a": 1, "b": 4, "r": 107,
        "triples": [[81, 80, 87], [94, 89, 95], [57, 55, 43]],
    },
    {
        "p": 109, "a": 0, "b": 11, "r": 127,
        "triples": [[70, 8, 94], [35, 33, 37], [19, 68, 26]],
    },
    {
        "p": 113, "a": 1, "b": 9, "r": 113,
        "triples": [[58, 98, 64], [65, 16, 70], [51, 66, 108]],
    },
    {
        "p": 127, "a": 0, "b": 3, "r": 127,
        "triples": [[21, 45, 43], [99, 70, 15], [16, 77, 40]],
    },
]

DEGREES = (13, 14, 15, 16)
BASE_SEED = 0x10383
RESIDUAL_PER_XQ = 10

# Column order by (e2, h, e3, e1) ascending: low fill-in observed on these
# dense homogeneous Macaulay matrices; rank is invariant under column order.
COLUMN_KEY = lambda m: (m[1], m[3], m[2], m[0])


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


def group_order_by_legendre(a: int, b: int, p: int) -> int:
    total = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            total += 2
    return total


def curve_x_coordinates(a: int, b: int, p: int):
    """All affine x-coordinates of E(F_p), and count of affine points."""
    sq = { (y * y) % p for y in range(p) }
    xs = []
    affine_points = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            xs.append(x)
            affine_points += 1
        elif rhs in sq:
            xs.append(x)
            affine_points += 2
    return xs, affine_points


def S3_coeffs(a: int, b: int, u: int, v: int, p: int):
    """Ascending coefficients of S_3(u,v,X) over F_p."""
    c2 = ((u - v) * (u - v)) % p
    c1 = (-2 * ((u + v) * ((u * v + a) % p) + 2 * b)) % p
    c0 = (((u * v - a) % p) ** 2 - 4 * b * (u + v)) % p
    return [c0, c1, c2]


def det4_mod(M, p: int) -> int:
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
        det = (det * pv) % p
        inv = pow(pv, p - 2, p)
        for r in range(i + 1, 4):
            if A[r][i] % p:
                f = (A[r][i] * inv) % p
                for c in range(i, 4):
                    A[r][c] = (A[r][c] - f * A[i][c]) % p
    return det % p


def S4_value(a: int, b: int, x1: int, x2: int, x3: int, xQ: int, p: int) -> int:
    """Res_X(S_3(x1,x2,X), S_3(x3,xQ,X)) via 4x4 Sylvester determinant."""
    f = S3_coeffs(a, b, x1, x2, p)
    g = S3_coeffs(a, b, x3, xQ, p)
    return det4_mod([f + [0], [0] + f, g + [0], [0] + g], p)


def elementary3(x1: int, x2: int, x3: int, p: int):
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
    e3 = (x1 * x2 % p * x3) % p
    return e1, e2, e3


def monomials_le(d: int):
    out = []
    for deg in range(d + 1):
        for i in range(deg + 1):
            for j in range(deg - i + 1):
                out.append((i, j, deg - i - j))
    return out


def monomials_degree(d: int):
    out = []
    for i in range(d + 1):
        for j in range(d - i + 1):
            for k in range(d - i - j + 1):
                out.append((i, j, k, d - i - j - k))
    return out


def eval_monomials(e1, e2, e3, monos, p: int):
    return [
        (pow(e1, i, p) * pow(e2, j, p) % p) * pow(e3, k, p) % p
        for (i, j, k) in monos
    ]


def invert_matrix_mod(A, p: int):
    n = len(A)
    aug = [A[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = None
        for r in range(c, n):
            if aug[r][c] % p:
                piv = r
                break
        if piv is None:
            return None
        if piv != c:
            aug[c], aug[piv] = aug[piv], aug[c]
        inv = pow(aug[c][c] % p, p - 2, p)
        rowc = aug[c]
        for k in range(2 * n):
            rowc[k] = (rowc[k] * inv) % p
        for r in range(n):
            if r != c and aug[r][c] % p:
                f = aug[r][c]
                rowr = aug[r]
                for k in range(2 * n):
                    rowr[k] = (rowr[k] - f * rowc[k]) % p
    return [row[n:] for row in aug]


def make_interpolation_inverse(p: int, blocked_x, seed: int, maxd: int = 5):
    monos = monomials_le(maxd)
    n = len(monos)
    rnd = random.Random(seed)
    while True:
        pts = []
        seen = set()
        tries = 0
        while len(pts) < n and tries < 200000:
            tries += 1
            t = (rnd.randrange(p), rnd.randrange(p), rnd.randrange(p))
            if t[0] == t[1] or t[2] in blocked_x or t in seen:
                continue
            seen.add(t)
            pts.append(t)
        A = [eval_monomials(*elementary3(*t, p), monos, p) for t in pts]
        inv = invert_matrix_mod(A, p)
        if inv is not None:
            return pts, monos, inv


def mat_vec(inv, vals, p: int):
    n = len(vals)
    out = []
    for i in range(n):
        row = inv[i]
        s = 0
        for j in range(n):
            s += row[j] * vals[j]
        out.append(s % p)
    return out


def homogenized_G(coeff4, monos_le4, p: int):
    G = {}
    for c, (i, j, k) in zip(coeff4, monos_le4):
        c %= p
        if c:
            G[(i, j, k, 4 - i - j - k)] = c
    return G


def build_macaulay_dense(G_list, D: int, p: int, col_index, row_monos):
    rows = []
    for G in G_list:
        terms = list(G.items())
        for m in row_monos:
            m0, m1, m2, m3 = m
            row = [0] * len(col_index)
            for (gi, gj, gk, gl), c in terms:
                j = col_index[(m0 + gi, m1 + gj, m2 + gk, m3 + gl)]
                row[j] = c
            rows.append(row)
    return rows


def make_arithmetic_tables(p: int):
    mul = [[(a * b) % p for b in range(p)] for a in range(p)]
    inv = [0] + [pow(a, p - 2, p) for a in range(1, p)]
    return mul, inv


def rank_dense_forward(A, ncols: int, p: int, mul, inv_tab, upper_bound: int = None):
    """Exact rank via sparse-forward Gaussian elimination over F_p.

    If upper_bound is given (the Koszul bound), we may stop as soon as that
    many pivot rows are found, because rank <= upper_bound always holds.
    """
    nrows = len(A)
    rr = 0
    for c in range(ncols):
        piv = -1
        for i in range(rr, nrows):
            if A[i][c]:
                piv = i
                break
        if piv < 0:
            continue
        if piv != rr:
            A[rr], A[piv] = A[piv], A[rr]
        rp = A[rr]
        inv = inv_tab[rp[c]]
        if inv != 1:
            sc = mul[inv]
            for k in range(c, ncols):
                v = rp[k]
                if v:
                    rp[k] = sc[v]
        items = [(k, rp[k]) for k in range(c, ncols) if rp[k]]
        for i in range(rr + 1, nrows):
            ri = A[i]
            fc = ri[c]
            if fc:
                mf = mul[fc]
                for k, v in items:
                    nv = ri[k] - mf[v]
                    if nv < 0:
                        nv += p
                    ri[k] = nv
        rr += 1
        if upper_bound is not None and rr == upper_bound:
            return rr
        if rr == nrows:
            break
    return rr


def comb3(n: int) -> int:
    if n < 3:
        return 0
    return n * (n - 1) * (n - 2) // 6


def comb3_shift(n: int) -> int:
    """C(n+3,3) for n >= 0."""
    return (n + 1) * (n + 2) * (n + 3) // 6


def predicted_rank(D: int) -> int:
    return 3 * comb3(D - 1) - 3 * comb3(D - 5) + comb3(D - 9)


def main():
    t0 = time.time()
    monos_le4 = monomials_le(4)
    monos_le5 = monomials_le(5)

    curve_records = []
    system_records = []
    rank_violations = []
    interp_violations = 0
    residual_violations = 0
    total_residual_checks = 0
    all_ok = True

    # Precompute column layouts and row monomials for each target degree.
    layouts = {}
    for D in DEGREES:
        cols = sorted(monomials_degree(D), key=COLUMN_KEY)
        col_index = {m: j for j, m in enumerate(cols)}
        layouts[D] = (len(cols), col_index, monomials_degree(D - 4))

    for ci, cdata in enumerate(CURVES):
        p = cdata["p"]
        a = cdata["a"]
        b = cdata["b"]
        r_expected = cdata["r"]
        triples = [tuple(t) for t in cdata["triples"]]

        if not is_prime(p) or (4 * a ** 3 + 27 * b ** 2) % p == 0:
            all_ok = False
            curve_records.append({"p": p, "error": "bad prime or singular"})
            continue
        r = group_order_by_legendre(a, b, p)
        if r != r_expected or not is_prime(r):
            all_ok = False
            curve_records.append({"p": p, "r": r, "error": "order mismatch"})
            continue
        xs, affine_points = curve_x_coordinates(a, b, p)
        if affine_points != r - 1:
            all_ok = False
            curve_records.append({"p": p, "error": "affine point mismatch"})
            continue
        xs_set = set(xs)
        for tri in triples:
            for xQ in tri:
                if xQ not in xs_set:
                    all_ok = False
                    curve_records.append(
                        {"p": p, "xQ": xQ, "error": "xQ not on curve"}
                    )

        # Interpolate tilde_S_4(e1,e2,e3; xQ) for all nine xQ on this curve.
        used_xQ = sorted({x for tri in triples for x in tri})
        blocked = set(used_xQ)
        pts, monos_int, inv_int = make_interpolation_inverse(
            p, blocked, BASE_SEED + 7919 * ci + p, 5
        )
        if monos_int != monos_le5:
            all_ok = False
            interp_violations += 1
            curve_records.append({"p": p, "error": "monomial basis mismatch"})

        xq_to_coeff = {}
        for xQ in used_xQ:
            vals = [S4_value(a, b, x1, x2, x3, xQ, p) for (x1, x2, x3) in pts]
            coeff5 = mat_vec(inv_int, vals, p)
            if any(coeff5[i] % p for i, m in enumerate(monos_le5) if sum(m) == 5):
                interp_violations += 1
                all_ok = False
            coeff4 = coeff5[:len(monos_le4)]
            if coeff4[monos_le4.index((0, 0, 4))] % p != 1:
                interp_violations += 1
                all_ok = False
            maxdeg = max(
                (sum(m) for i, m in enumerate(monos_le4) if coeff4[i] % p),
                default=-1,
            )
            if maxdeg != 4:
                interp_violations += 1
                all_ok = False
            xq_to_coeff[xQ] = coeff4

            # Deterministic fresh residual checks against direct S_4 resultant.
            rnd_res = random.Random(BASE_SEED + 31337 * ci + 17 * xQ + p)
            checked = 0
            while checked < RESIDUAL_PER_XQ:
                t = (rnd_res.randrange(p), rnd_res.randrange(p), rnd_res.randrange(p))
                if t[0] == t[1] or t[2] == xQ:
                    continue
                e1, e2, e3 = elementary3(*t, p)
                val = 0
                for c, (i, j, k) in zip(coeff4, monos_le4):
                    if c:
                        val = (val + c * pow(e1, i, p) % p *
                               pow(e2, j, p) % p * pow(e3, k, p)) % p
                true = S4_value(a, b, t[0], t[1], t[2], xQ, p)
                checked += 1
                total_residual_checks += 1
                if val != true:
                    residual_violations += 1
                    all_ok = False

        G_by_xQ = {
            xQ: homogenized_G(xq_to_coeff[xQ], monos_le4, p) for xQ in used_xQ
        }

        mul, inv_tab = make_arithmetic_tables(p)

        for ti, tri in enumerate(triples):
            G_list = [G_by_xQ[xQ] for xQ in tri]
            rec = {
                "p": p, "triple_index": ti, "xQ": list(tri),
                "ranks": {}, "expected": {}, "rows": {}, "cols": {},
                "kernel_dim": {}, "quotient_dim": {}, "rank_ok": {},
                "time_s": {},
            }
            for D in DEGREES:
                ncols, col_index, row_monos = layouts[D]
                A = build_macaulay_dense(G_list, D, p, col_index, row_monos)
                nrows = len(A)
                exp = predicted_rank(D)
                tt = time.time()
                rk = rank_dense_forward(A, ncols, p, mul, inv_tab, exp)
                dt = time.time() - tt
                qdim = ncols - rk
                okD = (rk == exp and qdim == 64)
                rec["ranks"][str(D)] = rk
                rec["expected"][str(D)] = exp
                rec["rows"][str(D)] = nrows
                rec["cols"][str(D)] = ncols
                rec["kernel_dim"][str(D)] = nrows - rk
                rec["quotient_dim"][str(D)] = qdim
                rec["rank_ok"][str(D)] = okD
                rec["time_s"][str(D)] = round(dt, 3)
                if not okD:
                    rank_violations.append({
                        "p": p, "triple_index": ti, "D": D,
                        "rank": rk, "expected": exp, "quotient_dim": qdim,
                    })
                    all_ok = False
            system_records.append(rec)

        curve_records.append({
            "p": p, "a": a, "b": b, "r": r,
            "triples": [list(t) for t in triples],
            "affine_points": affine_points,
        })

    elapsed = time.time() - t0
    ok = bool(all_ok and not rank_violations and
              not interp_violations and not residual_violations and
              len(system_records) == 18)
    conclusion = "supports" if ok else "refutes"

    hist = {}
    for rec in system_records:
        for D in DEGREES:
            ds = str(D)
            hist.setdefault(ds, {})
            key = str(rec["ranks"][ds])
            hist[ds][key] = hist[ds].get(key, 0) + 1

    results = {
        "task": "T-10383",
        "ok": ok,
        "conclusion": conclusion,
        "systems": len(system_records),
        "degrees": list(DEGREES),
        "expected_ranks": {str(D): predicted_rank(D) for D in DEGREES},
        "column_counts": {str(D): comb3_shift(D) for D in DEGREES},
        "expected_quotient_dim": 64,
        "rank_histograms": hist,
        "rank_violations": rank_violations,
        "interp_violations": interp_violations,
        "residual_checks": total_residual_checks,
        "residual_violations": residual_violations,
        "curves": curve_records,
        "systems_detail": system_records,
        "elapsed_s": round(elapsed, 3),
    }

    with open("results_t10383.json", "w") as f:
        json.dump(results, f, indent=1, sort_keys=True)

    print("T-10383 verification summary")
    print("  certified curves:", [(c["p"], c["a"], c["b"], c["r"])
                                  for c in curve_records])
    print("  systems:", len(system_records))
    print("  interpolation violations:", interp_violations)
    print("  residual checks:", total_residual_checks,
          "violations:", residual_violations)
    print("  expected ranks:", results["expected_ranks"])
    for D in DEGREES:
        ds = str(D)
        print("  D=%d: rows=%d cols=%d expected_rank=%d histogram=%s" % (
            D, 3 * comb3(D - 1), comb3_shift(D), predicted_rank(D),
            hist[ds]))
    print("  rank violations:", len(rank_violations))
    if rank_violations:
        print("  first violations:", rank_violations[:5])
    print("  elapsed seconds: %.2f" % elapsed)
    print("  conclusion:", conclusion)
    print("ECDLP_RESULT_JSON: " + json.dumps({
        "ok": ok,
        "conclusion": conclusion,
        "systems": len(system_records),
        "expected_ranks": results["expected_ranks"],
        "rank_histograms": hist,
        "rank_violations": len(rank_violations),
        "interp_violations": interp_violations,
        "residual_violations": residual_violations,
        "elapsed_s": results["elapsed_s"],
    }, separators=(",", ":")))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())

#!/usr/bin/env python3
"""
T-10234: Semi-regular Macaulay rank and degree-4 density of symmetrized Semaev S_4 systems over F_p.

Pure-stdlib Python 3. Deterministic (fixed seed). No network, no external packages.

Verifies:
  (1) tilde_S_4(e1,e2,e3;x_Q) interpolated exactly from the 4x4 Sylvester resultant
      S_4(x1,x2,x3,x_Q)=Res_X(S_3(x1,x2,X),S_3(x3,x_Q,X)) has total degree exactly 4
      with coefficient 1 on e3^4, and zero residual on >=50 independent random triples.
  (2) Homogenized Macaulay matrices M_D(G1,G2,G3) over F_p for D in {4,5,6,7,8}
      achieve the semi-regular Koszul ranks (3,12,30,60,102) with no syzygy drops,
      across >=6 certified prime-order curves x >=3 Q-triples (>=18 systems).
"""
import json
import random
import time

SEED = 20261230
random.seed(SEED)

# All monomials e1^i e2^j e3^k with total degree i+j+k <= 4  (35 monomials)
MONOS = [(i, j, k) for i in range(5) for j in range(5 - i) for k in range(5 - i - j)]
assert len(MONOS) == 35, len(MONOS)
MONO_IDX = {m: t for t, m in enumerate(MONOS)}
DEG4_MONOS = [m for m in MONOS if sum(m) == 4]  # degree-4 part

EXPECTED_RANKS = {4: 3, 5: 12, 6: 30, 7: 60, 8: 102}
DS = [4, 5, 6, 7, 8]

# ---------------------------------------------------------------------------
# Finite-field helpers
# ---------------------------------------------------------------------------
def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    t = pow(a, (p - 1) // 2, p)
    return p - 1 if t == p - 1 else t

def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        tmp = (t * t) % p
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

def primes_between(lo, hi):
    return [x for x in range(lo, hi + 1) if is_prime(x)]

def curve_order(a, b, p):
    s = 0
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        s += legendre(f, p)
    return p + 1 + s

def points_on_curve(a, b, p):
    pts = []
    for x in range(p):
        f = (x * x * x + a * x + b) % p
        y = sqrt_mod(f, p)
        if y is not None:
            pts.append((x, y % p))
            if y % p != 0:
                pts.append((x, (p - y) % p))
    return pts

# ---------------------------------------------------------------------------
# Curve selection: >=6 certified prime-order curves across distinct primes
# ---------------------------------------------------------------------------
def find_curves(n=6):
    curves = []
    used_p = set()
    for p in primes_between(101, 1009):
        if p in used_p:
            continue
        for a in range(0, 12):
            for bb in range(0, 12):
                if (4 * a * a * a + 27 * bb * bb) % p == 0:
                    continue
                r = curve_order(a, bb, p)
                if not is_prime(r):
                    continue
                pts = points_on_curve(a, bb, p)
                xs = sorted({x for x, y in pts})
                if len(xs) < 4:
                    continue
                curves.append({"p": p, "a": a, "b": bb, "r": r, "pts": pts, "xs": xs})
                used_p.add(p)
                break
            if curves and curves[-1]["p"] == p:
                break
        if len(curves) >= n:
            break
    return curves

# ---------------------------------------------------------------------------
# Semaev S_3 / S_4 via 4x4 Sylvester determinant over F_p
# ---------------------------------------------------------------------------
def s3_coeffs(u, v, p, a, b):
    A2 = ((u - v) ** 2) % p
    A1 = (-2 * (((u + v) * ((u * v + a) % p) + 2 * b)) % p) % p
    A0 = (((u * v - a) ** 2 - 4 * b * (u + v)) % p) % p
    return A2 % p, A1 % p, A0 % p

def s4_val(x1, x2, x3, x4, p, a, b):
    """S_4(x1,x2,x3,x4) = Res_X(S_3(x1,x2,X), S_3(x3,x4,X)), 4x4 Sylvester det."""
    A2, A1, A0 = s3_coeffs(x1, x2, p, a, b)
    B2, B1, B0 = s3_coeffs(x3, x4, p, a, b)
    mat = [
        [A2, A1, A0, 0],
        [0, A2, A1, A0],
        [B2, B1, B0, 0],
        [0, B2, B1, B0],
    ]
    det = 1
    for c in range(4):
        piv = -1
        for i in range(c, 4):
            if mat[i][c] % p:
                piv = i
                break
        if piv < 0:
            return 0
        if piv != c:
            mat[c], mat[piv] = mat[piv], mat[c]
            det = (-det) % p
        inv = pow(mat[c][c], -1, p)
        det = (det * mat[c][c]) % p
        for i in range(c + 1, 4):
            if mat[i][c] % p:
                f = (mat[i][c] * inv) % p
                for j in range(c, 4):
                    mat[i][j] = (mat[i][j] - f * mat[c][j]) % p
    return det % p

def elem_sym(x1, x2, x3, p):
    return ((x1 + x2 + x3) % p,
            (x1 * x2 + x2 * x3 + x3 * x1) % p,
            (x1 * x2 * x3) % p)

# ---------------------------------------------------------------------------
# Interpolation of tilde_S_4(e1,e2,e3;x_Q), total degree <= 4
# ---------------------------------------------------------------------------
def interpolate_tilde(candidates, p):
    """candidates: list of ((e1,e2,e3), value). Return 35 coeffs or None."""
    nmono = 35
    basis = {}          # pivot_col -> (norm_row, norm_val)
    selected = []       # (orig_row, orig_val) independent rows
    for e, val in candidates:
        e1, e2, e3 = e
        row = [(pow(e1, i, p) * pow(e2, j, p) * pow(e3, k, p)) % p
               for (i, j, k) in MONOS]
        v = val % p
        r = row[:]
        vv = v
        for pc in sorted(basis):
            brow, bval = basis[pc]
            if r[pc] % p:
                f = (r[pc] * pow(brow[pc], -1, p)) % p
                r = [(r[j] - f * brow[j]) % p for j in range(nmono)]
                vv = (vv - f * bval) % p
        pc = next((j for j in range(nmono) if r[j] % p), None)
        if pc is not None:
            inv = pow(r[pc], -1, p)
            r = [(x * inv) % p for x in r]
            vv = (vv * inv) % p
            basis[pc] = (r, vv)
            selected.append((row, v))
            if len(selected) == nmono:
                break
    if len(selected) < nmono:
        return None
    # Solve the 35x35 system (Gauss-Jordan on selected rows).
    n = len(selected)
    aug = [selected[i][0] + [selected[i][1]] for i in range(n)]
    pivcol = {}
    rr = 0
    for c in range(nmono):
        piv = -1
        for i in range(rr, n):
            if aug[i][c] % p:
                piv = i
                break
        if piv < 0:
            return None
        aug[rr], aug[piv] = aug[piv], aug[rr]
        inv = pow(aug[rr][c], -1, p)
        aug[rr] = [(x * inv) % p for x in aug[rr]]
        for i in range(n):
            if i != rr and aug[i][c] % p:
                f = aug[i][c] % p
                aug[i] = [(aug[i][j] - f * aug[rr][j]) % p for j in range(nmono + 1)]
        pivcol[c] = rr
        rr += 1
        if rr == n:
            break
    if len(pivcol) < nmono:
        return None
    coeffs = [aug[pivcol[c]][nmono] for c in range(nmono)]
    return coeffs

def tilde_eval(coeffs, e, p):
    e1, e2, e3 = e
    tot = 0
    for c, (i, j, k) in zip(coeffs, MONOS):
        if c:
            tot = (tot + c * pow(e1, i, p) * pow(e2, j, p) * pow(e3, k, p)) % p
    return tot % p

# ---------------------------------------------------------------------------
# Homogenized Macaulay matrix M_D(G1,G2,G3) and rank over F_p
# ---------------------------------------------------------------------------
def degree_d_monomials(nvars, d):
    """All monomials in nvars vars of total degree d, as exponent tuples."""
    out = []

    def rec(pos, left, cur):
        if pos == nvars - 1:
            out.append(tuple(cur + [left]))
            return
        for v in range(left + 1):
            rec(pos + 1, left - v, cur + [v])

    rec(0, d, [])
    return out

def macaulay_rank(coeffs_list, xqs, p, D):
    """
    coeffs_list: list of 3 tilde_S_4 coeff vectors (one per x_Q).
    Build M_D: rows = m*G_i (deg(m)=D-4), columns = degree-D monomials in (e1,e2,e3,h).
    """
    cols = degree_d_monomials(4, D)            # (i,j,k,l) sum D
    colidx = {m: t for t, m in enumerate(cols)}
    ncols = len(cols)

    # G_i homogeneous degree 4: monomial (i,j,k,l), i+j+k+l=4, l = 4-i-j-k
    Gs = []
    for coeffs in coeffs_list:
        g = {}
        for c, (i, j, k) in zip(coeffs, MONOS):
            if c % p == 0:
                continue
            l = 4 - i - j - k
            g[(i, j, k, l)] = c % p
        Gs.append(g)

    mults = degree_d_monomials(4, D - 4)       # degree D-4 multiplier monomials
    rows = []
    for g in Gs:
        for m in mults:
            row = {}
            for (gi, gj, gk, gl), gc in g.items():
                mono = (m[0] + gi, m[1] + gj, m[2] + gk, m[3] + gl)
                row[colidx[mono]] = (row.get(colidx[mono], 0) + gc) % p
            rows.append(row)

    # Gaussian elimination over F_p (sparse rows)
    rank = 0
    used = [False] * ncols
    # convert to dense-ish list keyed by dict for elimination
    mats = [dict(r) for r in rows]
    nrows = len(mats)
    rr = 0
    for c in range(ncols):
        piv = -1
        for i in range(rr, nrows):
            if c in mats[i] and mats[i][c] % p:
                piv = i
                break
        if piv < 0:
            continue
        mats[rr], mats[piv] = mats[piv], mats[rr]
        inv = pow(mats[rr][c], -1, p)
        mats[rr] = {k: (v * inv) % p for k, v in mats[rr].items()}
        for i in range(nrows):
            if i != rr and c in mats[i] and mats[i][c] % p:
                f = mats[i][c] % p
                ri = mats[i]
                rp = mats[rr]
                for k, v in rp.items():
                    nv = (ri.get(k, 0) - f * v) % p
                    if nv:
                        ri[k] = nv
                    elif k in ri:
                        del ri[k]
                ri.pop(c, None)
        rr += 1
        if rr == nrows:
            break
    return rr

# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------
def main():
    t0 = time.time()
    curves = find_curves(6)
    assert len(curves) >= 6, f"only {len(curves)} curves found"
    print(f"[curves] {[(c['p'], c['a'], c['b'], c['r']) for c in curves]}")

    results = {
        "curves": [],
        "systems": 0,
        "interpolation_ok": True,
        "degree4_ok": True,
        "e3_4_unit_ok": True,
        "residual_ok": True,
        "ranks": {},
        "rank_drops": [],
        "elapsed_s": 0.0,
    }
    allranks_ok = True

    for c in curves:
        p, a, b = c["p"], c["a"], c["b"]
        xs = c["xs"]
        # 3 distinct Q-triples with pairwise distinct x-coordinates
        triples = []
        for t in range(3):
            triples.append(random.sample(xs, 3))
        cres = {"p": p, "a": a, "b": b, "r": c["r"], "triples": [], "interpolations": []}

        for tri in triples:
            xq1, xq2, xq3 = tri
            coeffs_list = []
            for xq in (xq1, xq2, xq3):
                # Build interpolation candidates: random (x1,x2,x3) -> (e's, S_4 value)
                candidates = []
                attempts = 0
                while len(candidates) < 200 and attempts < 2000:
                    x1, x2, x3 = random.sample(range(p), 3)
                    e = elem_sym(x1, x2, x3, p)
                    v = s4_val(x1, x2, x3, xq, p, a, b)
                    candidates.append((e, v))
                    attempts += 1
                coeffs = interpolate_tilde(candidates, p)
                if coeffs is None:
                    results["interpolation_ok"] = False
                    cres["interpolations"].append({"x_Q": xq, "ok": False})
                    continue
                cres["interpolations"].append({"x_Q": xq, "ok": True})
                coeffs_list.append(coeffs)

                # (1a) total degree exactly 4
                deg4_nonzero = any(coeffs[MONO_IDX[m]] % p for m in DEG4_MONOS)
                deg_lt4_nonzero = any(coeffs[MONO_IDX[m]] % p for m in MONOS if sum(m) < 4)
                if not deg4_nonzero:
                    results["degree4_ok"] = False
                # (1b) coefficient 1 on e3^4
                e34 = coeffs[MONO_IDX[(0, 0, 4)]] % p
                if e34 != 1:
                    results["e3_4_unit_ok"] = False

                # (1c) zero residual on >=50 independent random triples
                bad = 0
                for _ in range(60):
                    x1, x2, x3 = random.sample(range(p), 3)
                    e = elem_sym(x1, x2, x3, p)
                    v_direct = s4_val(x1, x2, x3, xq, p, a, b)
                    v_interp = tilde_eval(coeffs, e, p)
                    if v_direct != v_interp:
                        bad += 1
                if bad > 0:
                    results["residual_ok"] = False

            if len(coeffs_list) < 3:
                continue
            results["systems"] += 1
            sres = {"triple": tri, "ranks": {}, "ranks_ok": True}
            for D in DS:
                rk = macaulay_rank(coeffs_list, tri, p, D)
                exp = EXPECTED_RANKS[D]
                ok = rk == exp
                if not ok:
                    allranks_ok = False
                    results["rank_drops"].append({"p": p, "triple": tri, "D": D, "rank": rk, "expected": exp})
                sres["ranks"][str(D)] = rk
                results["ranks"].setdefault(str(D), []).append(rk)
            cres["triples"].append(sres)
        results["curves"].append(cres)

    results["elapsed_s"] = round(time.time() - t0, 3)
    results["allranks_ok"] = allranks_ok and results["systems"] >= 18
    results["ok"] = True
    results["conclusion"] = ("supports" if (results["interpolation_ok"] and results["degree4_ok"]
                                            and results["e3_4_unit_ok"] and results["residual_ok"]
                                            and results["allranks_ok"] and results["systems"] >= 18)
                             else "refutes")
    print(f"[systems] {results['systems']}")
    print(f"[interpolation_ok={results['interpolation_ok']} degree4_ok={results['degree4_ok']} "
          f"e3_4_unit_ok={results['e3_4_unit_ok']} residual_ok={results['residual_ok']}]")
    print(f"[ranks] {results['ranks']}")
    print(f"[rank_drops] {results['rank_drops']}")
    print(f"[elapsed_s] {results['elapsed_s']}")
    print(f"[conclusion] {results['conclusion']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(results))
    return 0 if results["conclusion"] == "supports" else 1


if __name__ == "__main__":
    import sys
    sys.exit(main())

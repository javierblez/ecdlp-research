#!/usr/bin/env python3
"""T-10905: top-form initial-ideal predictor test on expanded 20-value pools.

Pure standard-library deterministic experiment on
  E/F_101: y^2 = x^3 + 6*x + 9   (r = 83)
  E/F_103: y^2 = x^3 + 5         (r = 97)
with the explicit 20-element pools from the task statement and all
C(20,2)=190 unordered pairs per curve (380 pairs total).

For every pair {q1,q2} this script:
  1. certifies the curve (prime p, r; nonsingular; exact group order; Hasse),
  2. interpolates tilde_S_4(e1,e2,e3;q) on the 56 monomials of total degree <= 5
     from the exact quadratic resultant Res_X(S_3(x1,x2,X), S_3(x3,q,X)),
     verifying that the degree-5 part vanishes, the e3^4 coefficient is 1, and
     checking 8 fresh deterministic residual evaluations per q,
  3. builds the homogeneous quartics G_q(e1,e2,e3,h) = h^4*tilde_S_4(e1/h,e2/h,e3/h;q)
     and the top forms F_q(e1,e2,e3) = G_q(e1,e2,e3,0),
  4. computes the reduced grevlex (e1>e2>e3>h) Groebner basis of (G_q1, G_q2) by
     Buchberger with the product criterion, and verifies monicity, reducedness,
     reduction of both inputs to zero, and all non-product S-pairs,
  5. computes the exact Hilbert numerator by inclusion-exclusion over all lcm
     subsets of the leading monomials,
  6. tests the top-form predictor: the minimal monomial generators of
     in(F_q1,F_q2) in degrees 4..7 (Macaulay linear algebra) plus one if
     gcd(F_q1(e1,e2,0), F_q2(e1,e2,0)) is nonconstant, and compares it with
     the actual reduced-basis size.

Prints ECDLP_RESULT_JSON as the final stdout line; exits 0 iff all checks pass.
"""
import itertools
import json
import math
import random
import sys
import time

# Explicit 20-value pools from the task statement.
POOLS = {
    101: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 19, 20, 27, 30, 32, 33, 35],
    103: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 19, 23, 27, 28, 30, 31, 32, 33, 34],
}
CURVES = [
    (101, 6, 9, 83),
    (103, 0, 5, 97),
]

# monomials (i,j,k) of total degree <= 5 in e1,e2,e3
MONS = [(i, j, d - i - j) for d in range(6)
        for i in range(d + 1) for j in range(d - i + 1)]
assert len(MONS) == 56

# grevlex key for 4 variables e1>e2>e3>h (total degree <= 16)
KEY = {}
for _i in range(17):
    for _j in range(17 - _i):
        for _k in range(17 - _i - _j):
            for _l in range(17 - _i - _j - _k):
                _d = _i + _j + _k + _l
                KEY[(_i, _j, _k, _l)] = ((_d << 20) | ((16 - _l) << 14) |
                                           ((16 - _k) << 7) | (16 - _j))
KGET = KEY.__getitem__
GENERIC_DEG4_PIVOTS = [(4, 0, 0), (3, 1, 0)]


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += 1
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def curve_points(p, a, b):
    sq = {}
    for y in range(p):
        sq.setdefault(y * y % p, y)
    pts = []
    for x in range(p):
        val = (x * x * x + a * x + b) % p
        if val in sq and val != 0:
            pts.append((x, sq[val]))
    return pts, sq


def certify_curve(p, a, b, r):
    errs = []
    if not is_prime(p):
        errs.append("p not prime")
    if not is_prime(r):
        errs.append("r not prime")
    if (4 * a ** 3 + 27 * b ** 2) % p == 0:
        errs.append("singular curve")
    cnt = p + 1 + sum(legendre(x * x * x + a * x + b, p) for x in range(p))
    if cnt != r:
        errs.append("point count %d != r=%d" % (cnt, r))
    if abs(r - (p + 1)) > 2 * math.isqrt(p) + 1:
        errs.append("Hasse bound violated")
    return errs, cnt


# ---------- S_3 / S_4 resultant ----------

def s3_coeffs(u, v, a, b, p):
    return ((u - v) ** 2 % p,
            (-2 * ((u + v) * (u * v + a) + 2 * b)) % p,
            ((u * v - a) ** 2 - 4 * b * (u + v)) % p)


def resultant_s4(x1, x2, x3, xq, a, b, p):
    A, B, C = s3_coeffs(x1, x2, a, b, p)
    D, E, F = s3_coeffs(x3, xq, a, b, p)
    return ((A * F - C * D) ** 2 - (A * E - B * D) * (B * F - C * E)) % p


def solve_linear(rows, vals, p):
    n = len(rows[0])
    M = [rows[i][:] + [vals[i]] for i in range(len(rows))]
    for c in range(n):
        piv = c
        while piv < len(M) and M[piv][c] % p == 0:
            piv += 1
        if piv >= len(M):
            raise ValueError("singular interpolation system")
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], -1, p)
        M[c] = [x * inv % p for x in M[c]]
        for r in range(len(M)):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], M[c])]
    return [M[i][n] for i in range(n)]


def interpolate_s4(p, a, b, xq):
    """Interpolate tilde_S_4(e1,e2,e3;xq) on the 56 monomials of degree <= 5."""
    rng = random.Random(1000003 * xq + 1009 * p)
    rows, vals, basis = [], [], {}
    credits = 0
    while len(rows) < 56:
        x1, x2, x3 = (rng.randrange(p) for _ in range(3))
        if x1 == x2 or x1 == x3 or x2 == x3 or x3 == xq:
            continue
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
        e3 = x1 * x2 * x3 % p
        row = [pow(e1, i, p) * pow(e2, j, p) % p * pow(e3, k, p) % p
               for i, j, k in MONS]
        r = row[:]
        for c in sorted(basis):
            f = r[c]
            if f:
                bc = basis[c]
                r = [(x - f * y) % p for x, y in zip(r, bc)]
        piv = next((c for c in range(56) if r[c]), None)
        if piv is None:
            continue
        inv = pow(r[piv], -1, p)
        basis[piv] = [x * inv % p for x in r]
        rows.append(row)
        vals.append(resultant_s4(x1, x2, x3, xq, a, b, p))
    coeffs = solve_linear(rows, vals, p)
    # fresh residual checks at deterministic points
    while credits < 8:
        x1, x2, x3 = (rng.randrange(p) for _ in range(3))
        if x1 == x2 or x1 == x3 or x2 == x3 or x3 == xq:
            continue
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
        e3 = x1 * x2 * x3 % p
        val = sum(c * pow(e1, i, p) * pow(e2, j, p) % p *
                  pow(e3, k, p) for c, (i, j, k) in zip(coeffs, MONS)) % p
        if val != resultant_s4(x1, x2, x3, xq, a, b, p):
            raise ValueError("interpolation residual check failed for q=%d" % xq)
        credits += 1
    deg5_ok = all(c == 0 for c, (i, j, k) in zip(coeffs, MONS)
                  if i + j + k == 5)
    e34_ok = coeffs[MONS.index((0, 0, 4))] == 1
    if not (deg5_ok and e34_ok):
        raise ValueError("bad tilde_S_4 shape for q=%d" % xq)
    return coeffs


# ---------- polynomial helpers in (e1,e2,e3,h) ----------

def add_scaled(dst, src, factor, shift, p):
    si, sj, sk, sl = shift
    for e, c in src.items():
        key = (e[0] + si, e[1] + sj, e[2] + sk, e[3] + sl)
        v = (dst.get(key, 0) + factor * c) % p
        if v:
            dst[key] = v
        elif key in dst:
            del dst[key]


def p_divides(a, b):
    return (a[0] <= b[0] and a[1] <= b[1] and
            a[2] <= b[2] and a[3] <= b[3])


def p_make_monic(poly, p, inv):
    e = max(poly, key=KGET)
    lc = poly[e]
    if lc == 1:
        return poly
    f = inv[lc]
    return {x: c * f % p for x, c in poly.items()}


def p_reduce(poly, basis_info, p):
    poly = dict(poly)
    rem = {}
    while poly:
        exp = max(poly, key=KGET)
        coeff = poly[exp]
        for lt, lcinv, b in basis_info:
            if (lt[0] <= exp[0] and lt[1] <= exp[1] and
                    lt[2] <= exp[2] and lt[3] <= exp[3]):
                shift = (exp[0] - lt[0], exp[1] - lt[1],
                         exp[2] - lt[2], exp[3] - lt[3])
                add_scaled(poly, b, (-coeff * lcinv) % p, shift, p)
                break
        else:
            rem[exp] = coeff
            del poly[exp]
    return rem


def p_spoly_info(fi, gi, p):
    lf, lcinvf, f = fi
    lg, lcinvg, g = gi
    lcm = tuple(max(lf[t], lg[t]) for t in range(4))
    sf = tuple(lcm[t] - lf[t] for t in range(4))
    sg = tuple(lcm[t] - lg[t] for t in range(4))
    out = {}
    add_scaled(out, f, lcinvf, sf, p)
    add_scaled(out, g, (-lcinvg) % p, sg, p)
    return out


def p_product_pair(lt1, lt2):
    return all(min(lt1[t], lt2[t]) == 0 for t in range(4))


def groebner_reduced(G, p, inv):
    """Reduced grevlex (e1>e2>e3>h) Groebner basis of the input polynomials."""
    basis = []
    for g in G:
        if not g:
            continue
        g = p_make_monic(dict(g), p, inv)
        lt = max(g, key=KGET)
        basis.append((lt, inv[g[lt]], g))
    pairs = [(i, j) for i in range(len(basis)) for j in range(i)]
    while pairs:
        best = 0
        bestd = None
        for idx, (i, j) in enumerate(pairs):
            lf = basis[i][0]
            lg = basis[j][0]
            d = sum(max(lf[t], lg[t]) for t in range(4))
            if bestd is None or d < bestd:
                bestd = d
                best = idx
        i, j = pairs.pop(best)
        if p_product_pair(basis[i][0], basis[j][0]):
            continue
        r = p_reduce(p_spoly_info(basis[i], basis[j], p), basis, p)
        if r:
            r = p_make_monic(r, p, inv)
            lt = max(r, key=KGET)
            new = len(basis)
            basis.append((lt, inv[r[lt]], r))
            for k in range(new):
                pairs.append((k, new))
    # drop basis elements whose leading monomial divides another's
    while True:
        changed = False
        lts = [b[0] for b in basis]
        for i in range(len(basis)):
            if any(i != j and p_divides(lts[j], lts[i])
                   for j in range(len(basis))):
                del basis[i]
                changed = True
                break
        if not changed:
            break
    out = []
    for i, (lt, _, b) in enumerate(basis):
        others = [x for j, x in enumerate(basis) if j != i]
        out.append(p_make_monic(p_reduce(b, others, p), p, inv))
    out.sort(key=lambda b: KEY[max(b, key=KGET)], reverse=True)
    return out


def verify_system(B, G, lts, p):
    """Check monicity, reducedness, input reduction and non-product S-pairs."""
    errs = []
    for i, poly in enumerate(B):
        if poly.get(lts[i]) != 1:
            errs.append("basis element not monic")
        for exp in poly:
            for j, lt2 in enumerate(lts):
                if j != i and p_divides(lt2, exp):
                    errs.append("basis not reduced")
    basis_info = [(lts[i], 1, B[i]) for i in range(len(B))]
    for g in G:
        if p_reduce(g, basis_info, p):
            errs.append("input G_i does not reduce to 0")
    spair_total = 0
    spair_reduced = 0
    product_pairs = 0
    for i in range(len(B)):
        for j in range(i):
            spair_total += 1
            lf, lg = lts[i], lts[j]
            if p_product_pair(lf, lg):
                product_pairs += 1
                continue
            sp = p_spoly_info((lf, 1, B[i]), (lg, 1, B[j]), p)
            spair_reduced += 1
            if p_reduce(sp, basis_info, p):
                errs.append("S-pair does not reduce to 0")
    return errs, spair_total, spair_reduced, product_pairs


def hilbert_numerator(lts):
    """Exact Hilbert numerator via inclusion-exclusion over lcm subsets."""
    dp = {(0, 0, 0, 0): 1}
    for lt in lts:
        ndp = dict(dp)
        for m, c in dp.items():
            nm = tuple(max(m[t], lt[t]) for t in range(4))
            ndp[nm] = ndp.get(nm, 0) - c
            if ndp[nm] == 0:
                del ndp[nm]
        dp = ndp
    numer = {}
    for m, c in dp.items():
        d = sum(m)
        numer[d] = numer.get(d, 0) + c
    return {d: c for d, c in sorted(numer.items()) if c}


# ---------- top-form predictors (degrees 4..8 linear algebra) ----------

def binary_poly_mod(a, b, p):
    a = a[:]
    b = b[:]
    while len(a) > 1 and a[-1] % p == 0:
        a.pop()
    while len(b) > 1 and b[-1] % p == 0:
        b.pop()
    while len(a) >= len(b) and not (len(a) == 1 and a[0] == 0):
        d = len(a) - len(b)
        f = a[-1] * pow(b[-1], -1, p) % p
        for i in range(len(b)):
            a[i + d] = (a[i + d] - f * b[i]) % p
        while len(a) > 1 and a[-1] % p == 0:
            a.pop()
    return a


def binary_poly_gcd(a, b, p):
    a = [x % p for x in a]
    b = [x % p for x in b]
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, binary_poly_mod(a, b, p)
    if a[-1] % p:
        iv = pow(a[-1], -1, p)
        a = [x * iv % p for x in a]
    return a


def e3_line_gcd(F1, F2, p):
    """gcd of the binary quartics F(e1,e2,0) of the two top forms."""
    b1 = [0] * 5
    b2 = [0] * 5
    for (i, j, k), cf in F1.items():
        if k == 0:
            b1[i] = (b1[i] + cf) % p
    for (i, j, k), cf in F2.items():
        if k == 0:
            b2[i] = (b2[i] + cf) % p
    while len(b1) > 1 and b1[-1] == 0:
        b1.pop()
    while len(b2) > 1 and b2[-1] == 0:
        b2.pop()
    g = binary_poly_gcd(b1, b2, p)
    return len(g) - 1, g


def mons3(d):
    ms = [(i, j, d - i - j) for i in range(d + 1) for j in range(d - i + 1)]
    ms.sort(key=lambda m: KEY[(m[0], m[1], m[2], 0)], reverse=True)
    return ms


def span_pivots(polys, d, p):
    """Minimal monomial generators of the degree-d part of span(polys)."""
    ms = mons3(d)
    idx = {m: i for i, m in enumerate(ms)}
    n = len(ms)
    rows = []
    for poly in polys:
        row = [0] * n
        for m, c in poly.items():
            if m[0] + m[1] + m[2] == d:
                row[idx[m]] = (row[idx[m]] + c) % p
        if any(row):
            rows.append(row)
    piv = 0
    pivcols = []
    for col in range(n):
        if piv >= len(rows):
            break
        pr = None
        for r in range(piv, len(rows)):
            if rows[r][col] % p:
                pr = r
                break
        if pr is None:
            continue
        rows[piv], rows[pr] = rows[pr], rows[piv]
        iv = pow(rows[piv][col], -1, p)
        rows[piv] = [x * iv % p for x in rows[piv]]
        for r in range(len(rows)):
            if r != piv and rows[r][col] % p:
                f = rows[r][col]
                rr = rows[piv]
                rows[r] = [(x - f * y) % p for x, y in zip(rows[r], rr)]
        pivcols.append(ms[col])
        piv += 1
    return pivcols


def mul_poly3(poly, mon, p):
    i, j, k = mon
    out = {}
    for (a, b, c), v in poly.items():
        key = (a + i, b + j, c + k)
        out[key] = (out.get(key, 0) + v) % p
    return {k_: v for k_, v in out.items() if v}


def divides3(a, b):
    return a[0] <= b[0] and a[1] <= b[1] and a[2] <= b[2]


def graded_initial_generators(F1, F2, p, maxdeg):
    """Minimal monomial generators of in(F_q1,F_q2) in degrees 4..maxdeg."""
    gens = []
    for d in range(4, maxdeg + 1):
        mons = [(i, j, d - 4 - i - j)
                for i in range(d - 3) for j in range(d - 4 - i + 1)]
        polys = []
        for F in (F1, F2):
            for mon in mons:
                polys.append(mul_poly3(F, mon, p))
        piv = span_pivots(polys, d, p)
        for m in piv:
            if not any(divides3(g, m) for g in gens):
                gens.append(m)
    return gens


def degree4_pivots(F1, F2, p):
    """Pivot monomials of the degree-4 parts of F_q1 and F_q2."""
    ms = mons3(4)
    rows = []
    for F in (F1, F2):
        rows.append([F.get(m, 0) % p for m in ms])
    piv = 0
    cols = []
    for col in range(len(ms)):
        if piv >= len(rows):
            break
        pr = None
        for r in range(piv, len(rows)):
            if rows[r][col]:
                pr = r
                break
        if pr is None:
            continue
        rows[piv], rows[pr] = rows[pr], rows[piv]
        iv = pow(rows[piv][col], -1, p)
        rows[piv] = [x * iv % p for x in rows[piv]]
        cols.append(ms[col])
        piv += 1
    return cols


# ---------- main experiment ----------

def build_top_forms(p, a, b, pool):
    """Interpolate every pool value; return top forms F_q and G_q dicts."""
    topf = {}
    Gs = {}
    for q in pool:
        coeffs = interpolate_s4(p, a, b, q)
        F = {}
        G = {}
        for cf, (i, j, k) in zip(coeffs, MONS):
            if not cf:
                continue
            d = i + j + k
            if d == 4:
                F[(i, j, k)] = cf
            if d <= 4:
                G[(i, j, k, 4 - d)] = cf
        if not F:
            raise ValueError("empty top form for q=%d" % q)
        topf[q] = F
        Gs[q] = G
    return topf, Gs


def main():
    t0 = time.time()
    violations = []
    residual_checks = 0
    total_spair = 0
    total_spair_reduced = 0
    total_product_pairs = 0
    per_curve = []
    all_pairs = []
    num_ok_pairs = 0
    pred_size_matches = 0
    full_lts_matches = 0
    size6_pairs = []
    nonmodal_pairs = []
    numerator_target = {0: 1, 4: -2, 8: 1}

    for (p, a, b, r) in CURVES:
        errs, point_count = certify_curve(p, a, b, r)
        for e in errs:
            violations.append("p=%d: %s" % (p, e))
        if point_count != r:
            violations.append("p=%d: point count mismatch" % p)
        pts, sq = curve_points(p, a, b)
        on = sorted(x for x, y in pts)
        off = sorted(x for x in range(p)
                     if (x * x * x + a * x + b) % p not in sq)
        pool = POOLS[p]
        if sorted(set(pool)) != pool or len(pool) != 20:
            violations.append("p=%d: bad pool" % p)
        for q in pool:
            if not (0 <= q < p):
                violations.append("p=%d: q=%d out of range" % (p, q))
        inv = [0] * p
        for x in range(1, p):
            inv[x] = pow(x, -1, p)

        topf, Gs = build_top_forms(p, a, b, pool)
        # residual check count: 8 per pool value
        residual_checks += 8 * len(pool)

        csize_counts = {}
        cshape_counts = {}
        c_num_ok = 0
        c_pred_ok = 0
        c_full_lts_ok = 0
        c_size6 = []
        c_nonmodal = []

        for q1, q2 in itertools.combinations(pool, 2):
            G = [Gs[q1], Gs[q2]]
            B = groebner_reduced(G, p, inv)
            lts = [max(poly, key=KGET) for poly in B]
            errs_pair, st, sr, pp = verify_system(B, G, lts, p)
            for e in errs_pair:
                violations.append("p=%d pair=(%d,%d): %s" % (p, q1, q2, e))
            total_spair += st
            total_spair_reduced += sr
            total_product_pairs += pp

            numer = hilbert_numerator(lts)
            num_ok = (numer == numerator_target)
            if num_ok:
                c_num_ok += 1
            else:
                violations.append(
                    "p=%d pair=(%d,%d): numerator %s != target"
                    % (p, q1, q2, numer))

            # top-form predictor
            F1, F2 = topf[q1], topf[q2]
            gcd_deg, gcd_poly = e3_line_gcd(F1, F2, p)
            gens7 = graded_initial_generators(F1, F2, p, 7)
            pred_size = len(gens7) + (1 if gcd_deg > 0 else 0)
            pred_ok = (pred_size == len(B))
            if pred_ok:
                c_pred_ok += 1
            else:
                violations.append(
                    "p=%d pair=(%d,%d): predictor size %d != actual %d"
                    % (p, q1, q2, pred_size, len(B)))
            gens8 = graded_initial_generators(F1, F2, p, 8)
            pred_lts = {(m[0], m[1], m[2], 0) for m in gens8}
            actual_lts_set = {tuple(t) for t in lts}
            full_match = (pred_lts == actual_lts_set)
            if full_match:
                c_full_lts_ok += 1
            else:
                violations.append(
                    "p=%d pair=(%d,%d): top-form leading monomial set mismatch"
                    % (p, q1, q2))

            piv = degree4_pivots(F1, F2, p)
            generic_pivots = (piv == GENERIC_DEG4_PIVOTS)
            A_zero = (F1.get((4, 0, 0), 0) == 0 or
                      F2.get((4, 0, 0), 0) == 0)
            size6 = (len(B) == 6)
            size6_expected = generic_pivots and (gcd_deg > 0)
            size6_cond_ok = (size6 == size6_expected)
            if not size6_cond_ok:
                violations.append(
                    "p=%d pair=(%d,%d): size-6 condition violated (size=%d, "
                    "generic=%s, gcd_deg=%d)"
                    % (p, q1, q2, len(B), generic_pivots, gcd_deg))
            if a == 0 and size6:
                violations.append(
                    "p=%d: size-6 basis on the a=0 curve at pair=(%d,%d)"
                    % (p, q1, q2))

            rec = {
                'p': p, 'q1': q1, 'q2': q2,
                'gb_size': len(B),
                'gb_degrees': sorted(sum(t) for t in lts),
                'leading_monomials': [list(t) for t in lts],
                'hilbert_numerator': {str(d): c for d, c in numer.items()},
                'numerator_ok': num_ok,
                'predictor_exact_size': pred_size,
                'predictor_exact_size_ok': pred_ok,
                'predictor_full_lts_match': full_match,
                'e3_line_gcd_degree': gcd_deg,
                'degree4_pivots': [list(t) for t in piv],
                'size6': size6,
                'size6_expected': size6_expected,
            }
            all_pairs.append(rec)
            csize_counts[str(len(B))] = csize_counts.get(str(len(B)), 0) + 1
            dm = sorted(sum(t) for t in lts)
            shape_key = "%d:%s" % (len(B), ",".join(map(str, dm)))
            cshape_counts[shape_key] = cshape_counts.get(shape_key, 0) + 1
            if size6:
                c_size6.append(rec)
            if len(B) != 5:
                c_nonmodal.append(rec)
        per_curve.append({
            'p': p, 'pairs': sum(csize_counts.values()),
            'size_counts': csize_counts, 'shape_counts': cshape_counts,
            'numerator_ok_pairs': c_num_ok,
            'predictor_exact_size_matches': c_pred_ok,
            'predictor_full_lts_matches': c_full_lts_ok,
            'size6_pairs': [{'p': x['p'], 'q1': x['q1'], 'q2': x['q2'],
                              'gb_size': x['gb_size'],
                              'gb_degrees': x['gb_degrees'],
                              'leading_monomials': x['leading_monomials'],
                              'e3_line_gcd_degree': x['e3_line_gcd_degree'],
                              'degree4_pivots': x['degree4_pivots']} for x in c_size6],
            'nonmodal_pairs': [{'p': x['p'], 'q1': x['q1'], 'q2': x['q2'],
                                 'gb_size': x['gb_size'],
                                 'gb_degrees': x['gb_degrees'],
                                 'leading_monomials': x['leading_monomials']} for x in c_nonmodal],
        })
        num_ok_pairs += c_num_ok
        pred_size_matches += c_pred_ok
        full_lts_matches += c_full_lts_ok

    total_pairs = len(all_pairs)
    size_counts = {}
    shape_counts = {}
    for x in all_pairs:
        size_counts[str(x['gb_size'])] = size_counts.get(str(x['gb_size']), 0) + 1
        key = "%d:%s" % (x['gb_size'], ",".join(map(str, x['gb_degrees'])))
        shape_counts[key] = shape_counts.get(key, 0) + 1

    # hypothesis-level booleans
    hyp_num_ok = all(x['numerator_ok'] for x in all_pairs)
    hyp_pred_ok = all(x['predictor_exact_size_ok'] for x in all_pairs)
    hyp_size6 = all((x['size6'] == x['size6_expected']) for x in all_pairs)
    hyp_no_size6_on_a0 = all(not x['size6'] for x in all_pairs if x['p'] == 103)
    hyp_ok = hyp_num_ok and hyp_pred_ok and hyp_size6 and hyp_no_size6_on_a0

    out = {
        'ok': (not violations) and hyp_ok,
        'pairs': total_pairs,
        'curves': per_curve,
        'size_counts': size_counts,
        'shape_counts': shape_counts,
        'numerator_ok_pairs': num_ok_pairs,
        'predictor_exact_size_matches': pred_size_matches,
        'predictor_full_lts_matches': full_lts_matches,
        'size6_pairs': [{'p': x['p'], 'q1': x['q1'], 'q2': x['q2'],
                          'gb_size': x['gb_size'],
                          'gb_degrees': x['gb_degrees'],
                          'leading_monomials': x['leading_monomials'],
                          'e3_line_gcd_degree': x['e3_line_gcd_degree'],
                          'degree4_pivots': x['degree4_pivots']} for x in all_pairs if x['size6']],
        'nonmodal_pairs': [{'p': x['p'], 'q1': x['q1'], 'q2': x['q2'],
                             'gb_size': x['gb_size'],
                             'gb_degrees': x['gb_degrees'],
                             'leading_monomials': x['leading_monomials']}
                            for x in all_pairs if x['gb_size'] != 5],
        'residual_checks': residual_checks,
        'spair_total': total_spair,
        'spair_nonproduct_reduced': total_spair_reduced,
        'product_criterion_pairs': total_product_pairs,
        'hypothesis': {
            'numerator_all_ok': hyp_num_ok,
            'predictor_size_all_ok': hyp_pred_ok,
            'size6_characterization_ok': hyp_size6,
            'no_size6_on_a0_curve': hyp_no_size6_on_a0,
        },
        'violations': violations[:20],
    }
    compact = {
        'ok': out['ok'],
        'pairs': out['pairs'],
        'numerator_ok_pairs': out['numerator_ok_pairs'],
        'predictor_exact_size_matches': out['predictor_exact_size_matches'],
        'predictor_full_lts_matches': out['predictor_full_lts_matches'],
        'size4_pairs': size_counts.get('4', 0),
        'size5_pairs': size_counts.get('5', 0),
        'size6_pairs': size_counts.get('6', 0),
        'residual_checks': out['residual_checks'],
        'spair_total': out['spair_total'],
        'spair_nonproduct_reduced': out['spair_nonproduct_reduced'],
    }
    # persist the summary, per-curve tables and the explicit non-modal /
    # size-6 pair lists (the full per-pair records are in the task context).
    with open('results_t10905.json', 'w') as f:
        json.dump({'summary': out, 'curves': per_curve}, f, indent=1)
    print(json.dumps(out))
    print('ECDLP_RESULT_JSON: ' + json.dumps(compact))
    return 0 if out['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())

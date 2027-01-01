#!/usr/bin/env python3
"""T-10886: repeated-pair census for symmetrized S_4 ideals.

Pure standard-library deterministic experiment on
  E/F_101: y^2 = x^3 + 6*x + 9   (r = 83)
  E/F_103: y^2 = x^3 + 5         (r = 97),
using the deterministic 14-element pool
  {x=0} union {first 10 on-curve x} union {first 4 off-curve x}
and all C(14,2)=91 unordered distinct pairs per curve (182 pairs total).

For every pair {q1,q2} this script:
  1. certifies the curve (prime p,r; nonsingular; exact group order r; Hasse);
  2. interpolates tilde_S_4(e1,e2,e3;q) on the 56 monomials of total degree<=5
     from the exact quadratic resultant Res_X(S_3(x1,x2,X),S_3(x3,q,X)),
     verifies the degree-5 part vanishes, the e3^4 coefficient is 1, and checks
     %d fresh deterministic residual evaluations per q;
  3. homogenizes G_q(e1,e2,e3,h)=h^4*tilde_S_4(e1/h,e2/h,e3/h;q);
  4. computes the reduced grevlex (e1>e2>e3>h) Groebner basis of (G_q1,G_q2)
     by Buchberger with the product criterion, and independently verifies
     monicity, reducedness, input reduction, and all non-product S-pairs;
  5. computes the exact Hilbert numerator by inclusion-exclusion;
  6. tests a top-form (degree-4 support) predictor: the leading monomial set of
     the reduced basis equals, for all 182 pairs, the minimal monomial
     generators of the initial ideal of the h=0 top forms F_q(e1,e2,e3),
     computed by graded linear algebra (Macaulay rank) in degrees 4..8.
     A compact predictor uses only degrees 4..7 plus the degree of
     gcd(F_q1(e1,e2,0),F_q2(e1,e2,0)); it is checked for exact size accuracy.
Prints ECDLP_RESULT_JSON as the final stdout line; exits 0 iff all checks pass.
"""
import itertools
import json
import math
import os
import random
import sys
import time

CURVES = [
    (101, 6, 9, 83),
    (103, 0, 5, 97),
]

# monomials (i,j,k) of total degree <= 5 in e1,e2,e3
MONS = [(i, j, d - i - j) for d in range(6)
        for i in range(d + 1) for j in range(d - i + 1)]
assert len(MONS) == 56
MONS35 = [(i, j, d - i - j) for d in range(5)
          for i in range(d + 1) for j in range(d - i + 1)]

# grevlex key for 4 variables e1>e2>e3>h, total degree <= 16
KEY = {}
for i in range(17):
    for j in range(17 - i):
        for k in range(17 - i - j):
            for l in range(17 - i - j - k):
                d = i + j + k + l
                KEY[(i, j, k, l)] = ((d << 20) | ((16 - l) << 14) |
                                     ((16 - k) << 7) | (16 - j))
KGET = KEY.__getitem__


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
        errs.append(f"point count {cnt} != r={r}")
    if abs(r - (p + 1)) > 2 * math.isqrt(p) + 1:
        errs.append("Hasse bound violated")
    return errs, cnt


# ---------- S_3 / S_4 resultant and interpolation ----------

def s3_coeffs(u, v, a, b, p):
    return ((u - v) ** 2 % p,
            (-2 * ((u + v) * (u * v + a) + 2 * b)) % p,
            ((u * v - a) ** 2 - 4 * b * (u + v)) % p)


def resultant_s4(x1, x2, x3, xq, a, b, p):
    A, B, C = s3_coeffs(x1, x2, a, b, p)
    D, E, F = s3_coeffs(x3, xq, a, b, p)
    return ((A * F - C * D) ** 2 - (A * E - B * D) * (B * F - C * E)) % p


def solve_linear(M, rhs, p):
    n = len(rhs)
    M = [row[:] + [rhs[i]] for i, row in enumerate(M)]
    for c in range(n):
        piv = c
        while M[piv][c] % p == 0:
            piv += 1
        M[c], M[piv] = M[piv], M[c]
        inv = pow(M[c][c], -1, p)
        M[c] = [x * inv % p for x in M[c]]
        Mc = M[c]
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                M[r] = [(x - f * y) % p for x, y in zip(M[r], Mc)]
    return [M[i][n] for i in range(n)]


def interpolate_s4(p, a, b, xq):
    rng = random.Random(1088600 + 1009 * p + 37 * xq)
    rows, vals, basis = [], [], {}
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
    # residual checks at fresh deterministic points
    credits = 0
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
            return coeffs, False, None
        credits += 1
    deg5_ok = all(c == 0 for c, (i, j, k) in zip(coeffs, MONS)
                  if i + j + k == 5)
    e34_ok = coeffs[MONS.index((0, 0, 4))] == 1
    return coeffs, deg5_ok and e34_ok, None


def build_pool(p, a, b):
    pts, sq = curve_points(p, a, b)
    on = sorted(x for x, y in pts)
    off = sorted(x for x in range(p)
                 if (x * x * x + a * x + b) % p not in sq)
    first_on = on[:10]
    first_off = off[:4]
    pool = sorted(set([0] + first_on + first_off))
    return pts, on, off, first_on, first_off, pool


# ---------- polynomials in (e1,e2,e3,h), grevlex e1>e2>e3>h ----------

def add_scaled(dst, src, factor, shift, p):
    si, sj, sk, sl = shift
    for e, c in src.items():
        key = (e[0] + si, e[1] + sj, e[2] + sk, e[3] + sl)
        v = (dst.get(key, 0) + factor * c) % p
        if v:
            dst[key] = v
        elif key in dst:
            del dst[key]


def divides(a, b):
    return (a[0] <= b[0] and a[1] <= b[1] and
            a[2] <= b[2] and a[3] <= b[3])


def make_monic(poly, p, inv):
    e = max(poly, key=KGET)
    lc = poly[e]
    if lc == 1:
        return poly
    f = inv[lc]
    return {x: c * f % p for x, c in poly.items()}


def reduce_poly(poly, basis_info, p):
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


def spoly_info(fi, gi, p):
    lf, lcinvf, f = fi
    lg, lcinvg, g = gi
    lcm = tuple(max(lf[t], lg[t]) for t in range(4))
    sf = tuple(lcm[t] - lf[t] for t in range(4))
    sg = tuple(lcm[t] - lg[t] for t in range(4))
    out = {}
    add_scaled(out, f, lcinvf, sf, p)
    add_scaled(out, g, (-lcinvg) % p, sg, p)
    return out


def product_pair(lt1, lt2):
    return all(min(lt1[t], lt2[t]) == 0 for t in range(4))


def groebner_plain(G, p, inv):
    basis = []
    for g in G:
        if not g:
            continue
        g = make_monic(dict(g), p, inv)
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
        if product_pair(basis[i][0], basis[j][0]):
            continue
        r = reduce_poly(spoly_info(basis[i], basis[j], p), basis, p)
        if r:
            r = make_monic(r, p, inv)
            lt = max(r, key=KGET)
            new = len(basis)
            basis.append((lt, inv[r[lt]], r))
            for k in range(new):
                pairs.append((k, new))
    while True:
        changed = False
        lts = [b[0] for b in basis]
        for i in range(len(basis)):
            if any(i != j and divides(lts[j], lts[i])
                   for j in range(len(basis))):
                del basis[i]
                changed = True
                break
        if not changed:
            break
    out = []
    for i, (lt, _, b) in enumerate(basis):
        others = [x for j, x in enumerate(basis) if j != i]
        out.append(make_monic(reduce_poly(b, others, p), p, inv))
    out.sort(key=lambda b: KEY[max(b, key=KGET)], reverse=True)
    return out


def verify_system(B, G, lts, p):
    errs = []
    for i, poly in enumerate(B):
        if poly.get(lts[i]) != 1:
            errs.append("basis element not monic")
        for exp in poly:
            for j, lt2 in enumerate(lts):
                if j != i and divides(lt2, exp):
                    errs.append("basis not reduced")
    basis_info = [(lts[i], 1, B[i]) for i in range(len(B))]
    for g in G:
        if reduce_poly(g, basis_info, p):
            errs.append("input G_i does not reduce to 0")
    spair_total = 0
    spair_reduced = 0
    product_pairs = 0
    for i in range(len(B)):
        for j in range(i):
            spair_total += 1
            lf, lg = lts[i], lts[j]
            if product_pair(lf, lg):
                product_pairs += 1
                continue
            sp = spoly_info((lf, 1, B[i]), (lg, 1, B[j]), p)
            spair_reduced += 1
            if reduce_poly(sp, basis_info, p):
                errs.append("S-pair does not reduce to 0")
    return errs, spair_total, spair_reduced, product_pairs


def hilbert_numerator(lts):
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


# ---------- top-form (leading degree-4) algebraic predictors ----------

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
        inv = pow(a[-1], -1, p)
        a = [x * inv % p for x in a]
    return a


def e3_line_gcd(F1, F2, p):
    # binary quartics F(e1,e2,0), coefficient list low-to-high in t=e1/e2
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
        inv = pow(rows[piv][col], -1, p)
        rows[piv] = [x * inv % p for x in rows[piv]]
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
    return {(a + i, b + j, c + k): v % p for (a, b, c), v in poly.items()}


def divides3(a, b):
    return a[0] <= b[0] and a[1] <= b[1] and a[2] <= b[2]


def graded_initial_generators(F1, F2, p, maxdeg):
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
    ms = mons3(4)
    rows = []
    for F in (F1, F2):
        rows.append([F.get(m, 0) % p for m in ms])
    piv = 0
    cols = []
    for col in range(len(ms)):
        if piv >= len(rows):
            break
        pr = next((r for r in range(piv, len(rows)) if rows[r][col]), None)
        if pr is None:
            continue
        rows[piv], rows[pr] = rows[pr], rows[piv]
        inv = pow(rows[piv][col], -1, p)
        rows[piv] = [x * inv % p for x in rows[piv]]
        cols.append(ms[col])
        piv += 1
    return cols


def main():
    t0 = time.time()
    violations = []
    curves_out = []
    pairs_out = []
    residual_checks = 0
    total_spair = 0
    total_spair_reduced = 0
    total_product_pairs = 0

    for (p, a, b, r) in CURVES:
        errs, point_count = certify_curve(p, a, b, r)
        violations.extend(f"p={p}: {e}" for e in errs)
        pts, on, off, first_on, first_off, pool = build_pool(p, a, b)
        if 0 not in pool:
            violations.append(f"p={p}: 0 missing from pool")
        if len(pool) != 14:
            violations.append(f"p={p}: pool size {len(pool)} != 14")
        inv = [0] * p
        for x in range(1, p):
            inv[x] = pow(x, -1, p)

        coeffs = {}
        q_data = []
        topf = {}
        Gs = {}
        for q in pool:
            c, ok, _ = interpolate_s4(p, a, b, q)
            coeffs[q] = c
            residual_checks += 8
            if not ok:
                violations.append(f"p={p} q={q}: interpolation check failed")
            val = (q * q * q + a * q + b) % p
            on_curve = (val != 0 and legendre(val, p) == 1)
            F = {(i, j, k): cf for cf, (i, j, k) in zip(c, MONS35)
                 if i + j + k == 4}
            topf[q] = F
            g = {}
            for cf, (i, j, k) in zip(c, MONS35):
                if cf:
                    g[(i, j, k, 4 - i - j - k)] = cf
            Gs[q] = g
            lt4 = max(F, key=lambda ijk: KEY[(ijk[0], ijk[1], ijk[2], 0)])
            ltG = max(g, key=KGET)
            zeros = sorted([list(m) for m, v in F.items() if v == 0])
            q_data.append({
                'q': q,
                'on_curve': on_curve,
                'top_form': {f"{i},{j},{k}": v for (i, j, k), v in
                             sorted(F.items())},
                'top_degree4_zero_count': len(zeros),
                'top_degree4_zeros': zeros,
                'top_leading_monomial_3var': list(lt4),
                'e1_4_coefficient': F.get((4, 0, 0), 0),
                'G_leading_monomial_4var': list(ltG),
            })

        curves_out.append({
            'p': p, 'a': a, 'b': b, 'r': r,
            'point_count': point_count,
            'on_curve_x_count': len(on),
            'off_curve_x_count': len(off),
            'first10_on_curve_x': first_on,
            'first4_off_curve_x': first_off,
            'pool': pool,
            'pool_size': len(pool),
            'q_data': q_data,
        })

        for q1, q2 in itertools.combinations(pool, 2):
            G = [Gs[q1], Gs[q2]]
            B = groebner_plain(G, p, inv)
            lts = [max(poly, key=KGET) for poly in B]
            errs, st, sr, pp = verify_system(B, G, lts, p)
            total_spair += st
            total_spair_reduced += sr
            total_product_pairs += pp
            violations.extend(f"p={p} pair=({q1},{q2}): {e}" for e in errs)
            numer = hilbert_numerator(lts)
            degrees = sorted(sum(t) for t in lts)

            F1, F2 = topf[q1], topf[q2]
            gcd_deg, gcd_poly = e3_line_gcd(F1, F2, p)
            gens7 = graded_initial_generators(F1, F2, p, 7)
            gens8 = graded_initial_generators(F1, F2, p, 8)
            pred_size = len(gens7) + (1 if gcd_deg > 0 else 0)
            actual_lts_set = {tuple(t) for t in lts}
            pred_lts_set = {(m[0], m[1], m[2], 0) for m in gens8}
            full_lts_match = (pred_lts_set == actual_lts_set)
            if not full_lts_match:
                violations.append(
                    f"p={p} pair=({q1},{q2}): top-form lts mismatch")
            piv4 = degree4_pivots(F1, F2, p)
            A_zero = (F1.get((4, 0, 0), 0) == 0 or
                      F2.get((4, 0, 0), 0) == 0)
            simple_nonmodal = A_zero or (gcd_deg > 0)
            actual_nonmodal = (len(B) != 5 or
                               degrees != [4, 4, 5, 6, 7])

            pairs_out.append({
                'p': p, 'q1': q1, 'q2': q2,
                'q1_on_curve': (q1 in on), 'q2_on_curve': (q2 in on),
                'q0_involved': (q1 == 0 or q2 == 0),
                'a_zero_curve': (a == 0),
                'top_zero_counts': [len([1 for m, v in F1.items()
                                         if v == 0]),
                                    len([1 for m, v in F2.items()
                                         if v == 0])],
                'lt_G1': list(max(Gs[q1], key=KGET)),
                'lt_G2': list(max(Gs[q2], key=KGET)),
                'degree4_pivots_3var': [list(t) for t in piv4],
                'e1_4_coeff_zero_in_pair': A_zero,
                'e3_line_gcd_degree': gcd_deg,
                'e3_line_gcd_coefficients_low_to_high': gcd_poly,
                'gb_size': len(B),
                'gb_degrees': degrees,
                'leading_monomials': [list(t) for t in lts],
                'hilbert_numerator': {str(d): c for d, c in numer.items()},
                'numerator_is_1_minus_2t4_plus_t8': (
                    numer == {0: 1, 4: -2, 8: 1}),
                'predictor_exact_size': pred_size,
                'predictor_exact_size_ok': (pred_size == len(B)),
                'predictor_full_lts_match': full_lts_match,
                'simple_flag_nonmodal': simple_nonmodal,
                'actual_nonmodal_shape': actual_nonmodal,
            })

    # summary and predictor contingency tables
    num_ok = sum(1 for x in pairs_out
                 if x['numerator_is_1_minus_2t4_plus_t8'])
    size_counts = {}
    shape_counts = {}
    for x in pairs_out:
        size_counts[str(x['gb_size'])] = size_counts.get(str(x['gb_size']), 0) + 1
        key = f"{x['gb_size']}:" + ",".join(map(str, x['gb_degrees']))
        shape_counts[key] = shape_counts.get(key, 0) + 1

    pred_size_ok = sum(1 for x in pairs_out if x['predictor_exact_size_ok'])
    lts_ok = sum(1 for x in pairs_out if x['predictor_full_lts_match'])

    def confusion(flag_key):
        tp = sum(1 for x in pairs_out
                 if x[flag_key] and x['actual_nonmodal_shape'])
        fp = sum(1 for x in pairs_out
                 if x[flag_key] and not x['actual_nonmodal_shape'])
        fn = sum(1 for x in pairs_out
                 if not x[flag_key] and x['actual_nonmodal_shape'])
        tn = sum(1 for x in pairs_out
                 if not x[flag_key] and not x['actual_nonmodal_shape'])
        return {'tp': tp, 'fp': fp, 'fn': fn, 'tn': tn}

    simple_conf = confusion('simple_flag_nonmodal')
    # q=0 predictor of size 4
    q0_tp = sum(1 for x in pairs_out
                if x['q0_involved'] and x['gb_size'] == 4)
    q0_fp = sum(1 for x in pairs_out
                if x['q0_involved'] and x['gb_size'] != 4)
    q0_fn = sum(1 for x in pairs_out
                if not x['q0_involved'] and x['gb_size'] == 4)
    q0_tn = sum(1 for x in pairs_out
                if not x['q0_involved'] and x['gb_size'] != 4)

    summary = {
        'ok': not violations,
        'pairs': len(pairs_out),
        'numerator_ok_pairs': num_ok,
        'size_counts': size_counts,
        'shape_counts': shape_counts,
        'predictor_exact_size_matches': pred_size_ok,
        'predictor_full_lts_matches': lts_ok,
        'simple_support_confusion': simple_conf,
        'q0_size4_confusion': {'tp': q0_tp, 'fp': q0_fp,
                               'fn': q0_fn, 'tn': q0_tn},
        'residual_checks': residual_checks,
        'spair_total': total_spair,
        'spair_nonproduct_reduced': total_spair_reduced,
        'product_criterion_pairs': total_product_pairs,
        'violations': violations[:20],
        'runtime_s': round(time.time() - t0, 2),
    }
    out = {'summary': summary, 'curves': curves_out, 'pairs': pairs_out}

    if os.path.exists('results_t10886.json'):
        try:
            stored = json.load(open('results_t10886.json'))
            if stored.get('pairs') != pairs_out:
                violations.append('stored pairs mismatch')
            if stored.get('curves') != curves_out:
                violations.append('stored curves mismatch')
        except Exception as exc:
            violations.append(f'stored results unreadable: {exc}')
    if violations:
        summary['ok'] = False
        summary['violations'] = violations[:20]
    if not os.path.exists('results_t10886.json'):
        with open('results_t10886.json', 'w') as f:
            json.dump(out, f, indent=1)
    print(json.dumps(out))
    compact = {
        'ok': summary['ok'],
        'pairs': len(pairs_out),
        'numerator_ok_pairs': num_ok,
        'size4_pairs': size_counts.get('4', 0),
        'size5_pairs': size_counts.get('5', 0),
        'size6_pairs': size_counts.get('6', 0),
        'predictor_exact_size_matches': pred_size_ok,
        'predictor_full_lts_matches': lts_ok,
        'simple_tp': simple_conf['tp'],
        'simple_fp': simple_conf['fp'],
        'simple_fn': simple_conf['fn'],
        'residual_checks': residual_checks,
        'spair_nonproduct_reduced': total_spair_reduced,
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(compact))
    return 0 if summary['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())

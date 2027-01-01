#!/usr/bin/env python3
"""T-10951: exhaustive arithmetic-triple census on E/F_139: y^2 = x^3 + 2.

Pure standard-library, deterministic verifier.  It:
  1. Certifies p=139 and r=163 prime, nonsingular y^2=x^3+2 (discriminant
     108 mod 139), exact Legendre point count #E(F_139)=163, and Hasse bound.
  2. Enumerates all 81 affine on-curve x-values with the smaller square-root y,
     computes arithmetic triples (x(Q), x(2Q), x(3Q)), verifies Q,2Q,3Q are on
     E, distinct entries, [163]Q=O, and that the triples fill all on-curve x.
  3. Interpolates the symmetrized fourth Semaev polynomial
     tilde_S_4(e1,e2,e3; x_Q) on the 56 monomials of total degree <=5 from the
     exact quadratic resultant Res_X(S_3(x1,x2,X), S_3(x3,x_Q,X)) using a
     fixed rank-56 interpolation matrix; checks degree-5 part is zero, e3^4
     coefficient is 1, and fresh direct resultant residuals match.
  4. Homogenizes the three quartics G_q(e1,e2,e3,h)=h^4 tilde_S_4(e1/h,...;q)
     for each triple (x(Q),x(2Q),x(3Q)) and computes every reduced grevlex
     (e1>e2>e3>h) Groebner basis by Buchberger's algorithm with the product
     criterion, then independently verifies monicity, reducedness, minimality,
     input reduction, and every non-product S-pair of the final basis.
  5. Computes the exact Hilbert numerator by inclusion-exclusion over lcm
     subsets for every triple, records basis size, degree multiset, leading
     monomials, term counts and numerator, and groups triples by exact
     leading-monomial set.
  6. Tests whether the size!=17 exception x(Q) set is a union of complete
     order-3 orbits under x -> 42*x mod 139 and whether arithmetic triples are
     phi-equivariant (42^2+42+1=0 mod 139), and checks the canonical smaller y
     is constant on every orbit.

Prints ECDLP_RESULT_JSON as the final stdout line; exits 0 iff all checks pass.
"""
import heapq
import json
import math
import os
import sys
import time

P, A, B, R = 139, 0, 2, 163
MULT = 42  # order-3 automorphism multiplier: 42^2 + 42 + 1 = 0 mod 139

LM_A = ((0, 0, 10, 0), (1, 0, 8, 0), (0, 1, 8, 0), (2, 0, 6, 0),
        (1, 1, 6, 0), (0, 2, 6, 0), (3, 0, 4, 0), (2, 1, 4, 0),
        (1, 2, 4, 0), (0, 3, 4, 0), (1, 3, 2, 0), (0, 4, 2, 0),
        (1, 4, 0, 0), (0, 5, 0, 0), (4, 0, 0, 0), (3, 1, 0, 0),
        (2, 2, 0, 0))

MONS = [(i, j, d - i - j) for d in range(6)
        for i in range(d + 1) for j in range(d - i + 1)]
assert len(MONS) == 56
MON_INDEX = {m: idx for idx, m in enumerate(MONS)}

# Encoded monomial in (e1,e2,e3,h) = (i,j,k,l):
#   E = ((i+j+k+l)<<24) | ((C-l)<<16) | ((C-k)<<8) | (C-j), C=64, base 256.
# Numeric order on E equals grevlex e1>e2>e3>h; multiplication is
# E(m1*m2) = E1 + E2 - BIAS, so shifts reduce to integer addition.
C = 64
BIAS = C * (256 * 256 + 256 + 1)


def enc(i, j, k, l):
    return ((i + j + k + l) << 24) | ((C - l) << 16) | ((C - k) << 8) | (C - j)


def dec(e):
    d = e >> 24
    l = C - ((e >> 16) & 255)
    k = C - ((e >> 8) & 255)
    j = C - (e & 255)
    i = d - l - k - j
    return (i, j, k, l)


def msum(e):
    return (e >> 24) + ((e >> 16) & 255) + ((e >> 8) & 255) + (e & 255)


def divides(lt, ex):
    # lt divides ex in original exponents (i,j,k,l)
    return (((lt >> 16) & 255) >= ((ex >> 16) & 255) and
            ((lt >> 8) & 255) >= ((ex >> 8) & 255) and
            (lt & 255) >= (ex & 255) and msum(lt) <= msum(ex))


def lcm_code(e1, e2):
    i1, j1, k1, l1 = dec(e1)
    i2, j2, k2, l2 = dec(e2)
    return enc(max(i1, i2), max(j1, j2), max(k1, k2), max(l1, l2))


def product_pair(e1, e2):
    f1 = (e1 >> 16) & 255
    f2 = (e2 >> 16) & 255
    g1 = (e1 >> 8) & 255
    g2 = (e2 >> 8) & 255
    h1 = e1 & 255
    h2 = e2 & 255
    if f1 < C and f2 < C:
        return False
    if g1 < C and g2 < C:
        return False
    if h1 < C and h2 < C:
        return False
    # i = msum(e) - 3C; i==0 iff msum == 3C
    i1_zero = (msum(e1) == 3 * C)
    i2_zero = (msum(e2) == 3 * C)
    return i1_zero or i2_zero


class LCG:
    def __init__(self, seed):
        self.s = seed & 0x7fffffff

    def next(self):
        self.s = (1103515245 * self.s + 12345) & 0x7fffffff
        return self.s

    def rand(self, mod):
        return self.next() % mod


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def certify_curve(p, a, b, r):
    errs = []
    if not is_prime(p):
        errs.append("p not prime")
    if not is_prime(r):
        errs.append("r not prime")
    disc = (4 * a ** 3 + 27 * b ** 2) % p
    if disc == 0:
        errs.append("singular curve")
    cnt = p + 1 + sum(legendre(x ** 3 + a * x + b, p) for x in range(p))
    if cnt != r:
        errs.append(f"point count {cnt} != r={r}")
    if abs(r - (p + 1)) > 2 * math.isqrt(p) + 1:
        errs.append("Hasse bound violation")
    return errs, cnt, disc


def ec_add(Pt, Qt, a, p):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, Pt, a, p):
    res = None
    cur = Pt
    while k:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def enumerate_points(p, a, b):
    pts = []
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            continue
        if legendre(v, p) != 1:
            continue
        y = None
        for cand in range(p):
            if cand * cand % p == v:
                y = cand
                break
        if y is None:
            raise RuntimeError("sqrt failed")
        y_small = min(y, p - y)
        pts.append((x, y_small))
    return pts


# ---------- S_3, resultant and interpolation ----------

def s3_coeffs(u, v, a, b, p):
    A2 = (u - v) ** 2 % p
    B2 = (-2 * ((u + v) * (u * v + a) + 2 * b)) % p
    C2 = ((u * v - a) ** 2 - 4 * b * (u + v)) % p
    return A2, B2, C2


def resultant_s4(x1, x2, x3, xq, a, b, p):
    A2, B2, C2 = s3_coeffs(x1, x2, a, b, p)
    D2, E2, F2 = s3_coeffs(x3, xq, a, b, p)
    return ((A2 * F2 - C2 * D2) ** 2 -
            (A2 * E2 - B2 * D2) * (B2 * F2 - C2 * E2)) % p


def monomial_row(e1, e2, e3, p):
    p1 = [1] * 6
    p2 = [1] * 6
    p3 = [1] * 6
    for t in range(1, 6):
        p1[t] = p1[t - 1] * e1 % p
        p2[t] = p2[t - 1] * e2 % p
        p3[t] = p3[t - 1] * e3 % p
    return [p1[i] * p2[j] % p * p3[k] % p for i, j, k in MONS]


def build_interpolation_matrix(p, a, b, on_curve_x):
    rng = LCG(1095100 + 1000 * p)
    rows = []
    samples = []
    seen = set()
    while len(rows) < 56:
        x1 = rng.rand(p)
        x2 = rng.rand(p)
        x3 = rng.rand(p)
        # choose x3 off-curve so it never coincides with any on-curve x_Q
        if x3 in on_curve_x or x1 == x2 or x1 == x3 or x2 == x3:
            continue
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
        e3 = x1 * x2 * x3 % p
        if (e1, e2, e3) in seen:
            continue
        seen.add((e1, e2, e3))
        rows.append(monomial_row(e1, e2, e3, p))
        samples.append((x1, x2, x3))
    n = 56
    M = [rows[i][:] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = col
        while piv < n and M[piv][col] == 0:
            piv += 1
        if piv == n:
            raise RuntimeError("singular interpolation matrix")
        M[col], M[piv] = M[piv], M[col]
        invp = pow(M[col][col], p - 2, p)
        M[col] = [(v * invp) % p for v in M[col]]
        Mc = M[col]
        for rr in range(n):
            if rr != col and M[rr][col]:
                f = M[rr][col]
                Mr = M[rr]
                M[rr] = [(Mr[j] - f * Mc[j]) % p for j in range(2 * n)]
    invM = [row[n:] for row in M]
    # fresh residual checks, also using off-curve x3
    check = []
    seen2 = set()
    while len(check) < 8:
        x1 = rng.rand(p)
        x2 = rng.rand(p)
        x3 = rng.rand(p)
        if x3 in on_curve_x or x1 == x2 or x1 == x3 or x2 == x3:
            continue
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
        e3 = x1 * x2 * x3 % p
        if (e1, e2, e3) in seen or (e1, e2, e3) in seen2:
            continue
        seen2.add((e1, e2, e3))
        check.append((x1, x2, x3, e1, e2, e3))
    return samples, invM, check


def interpolate_s4(xq, a, b, p, samples, invM):
    ys = [resultant_s4(x1, x2, x3, xq, a, b, p) for x1, x2, x3 in samples]
    out = []
    for i in range(56):
        row = invM[i]
        s = 0
        for j in range(56):
            s += row[j] * ys[j]
        out.append(s % p)
    return out


def eval_tilde(coeffs, e1, e2, e3, p):
    p1 = [1] * 6
    p2 = [1] * 6
    p3 = [1] * 6
    for t in range(1, 6):
        p1[t] = p1[t - 1] * e1 % p
        p2[t] = p2[t - 1] * e2 % p
        p3[t] = p3[t - 1] * e3 % p
    total = 0
    for c, (i, j, k) in zip(coeffs, MONS):
        total += c * p1[i] * p2[j] % p * p3[k]
    return total % p


# ---------- encoded polynomial arithmetic and Groebner bases ----------

def add_scaled(dst, src, factor, addconst, p):
    # key in dst for term m of src multiplied by shift is E_m + addconst
    for m, c in src.items():
        key = m + addconst
        add = (factor * c) % p
        old = dst.get(key)
        if old is None:
            if add:
                dst[key] = add
        else:
            v = (old + add) % p
            if v:
                dst[key] = v
            else:
                del dst[key]


def make_monic(poly, p):
    lt = max(poly)
    lc = poly[lt]
    if lc == 1:
        return poly, lt
    invlc = pow(lc, p - 2, p)
    return {m: (c * invlc) % p for m, c in poly.items()}, lt


def binfo(lt, poly):
    fl = (lt >> 16) & 255
    fk = (lt >> 8) & 255
    fj = lt & 255
    sl = (lt >> 24) + fl + fk + fj
    return (lt, poly, fl, fk, fj, sl)


def reduce_poly(poly, basis_info, p):
    work = dict(poly)
    rem = {}
    while work:
        exp = max(work)
        coeff = work[exp]
        fex_l = (exp >> 16) & 255
        fex_k = (exp >> 8) & 255
        fex_j = exp & 255
        sex = (exp >> 24) + fex_l + fex_k + fex_j
        chosen = None
        for lt, b, fl, fk, fj, sl in basis_info:
            if fl >= fex_l and fk >= fex_k and fj >= fex_j and sl <= sex:
                chosen = (lt, b)
                break
        if chosen is None:
            rem[exp] = coeff
            del work[exp]
            continue
        lt, b = chosen
        add_scaled(work, b, (-coeff) % p, exp - lt, p)
        if work.get(exp) == 0:
            del work[exp]
    return rem


def spoly(b_i, b_j, lc, p):
    lt1, b1 = b_i
    lt2, b2 = b_j
    out = {}
    add_scaled(out, b1, 1, lc - lt1, p)
    add_scaled(out, b2, (-1) % p, lc - lt2, p)
    return out


def groebner_reduced(G, p):
    basis = []
    infos = []
    for g in G:
        if not g:
            continue
        g, lt = make_monic(dict(g), p)
        basis.append((lt, g))
        infos.append(binfo(lt, g))
    heap = []
    counter = 0
    for j in range(len(basis)):
        for i in range(j):
            lc = lcm_code(basis[i][0], basis[j][0])
            heapq.heappush(heap, (lc >> 24, counter, lc, i, j))
            counter += 1
    while heap:
        _, _, lc, i, j = heapq.heappop(heap)
        if product_pair(basis[i][0], basis[j][0]):
            continue
        r = reduce_poly(spoly(basis[i], basis[j], lc, p), infos, p)
        if r:
            r, lt = make_monic(r, p)
            new = len(basis)
            basis.append((lt, r))
            infos.append(binfo(lt, r))
            for k in range(new):
                lkc = lcm_code(basis[k][0], lt)
                heapq.heappush(heap, (lkc >> 24, counter, lkc, k, new))
                counter += 1
    # minimalize leading monomials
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
    # interreduce to the unique reduced grevlex basis
    out = []
    for i, (lt, b) in enumerate(basis):
        info = [binfo(lt2, b2) for j, (lt2, b2) in enumerate(basis) if j != i]
        r, lt_new = make_monic(reduce_poly(b, info, p), p)
        out.append(r)
    out.sort(key=lambda poly: max(poly), reverse=True)
    return out


def hilbert_numerator(lts):
    dp = {(0, 0, 0, 0): 1}
    for lt in lts:
        ndp = dict(dp)
        for m, c in dp.items():
            nm = (max(m[0], lt[0]), max(m[1], lt[1]),
                  max(m[2], lt[2]), max(m[3], lt[3]))
            ndp[nm] = ndp.get(nm, 0) - c
            if ndp[nm] == 0:
                del ndp[nm]
        dp = ndp
    numer = {}
    for m, c in dp.items():
        d = sum(m)
        numer[d] = numer.get(d, 0) + c
    return {d: c for d, c in sorted(numer.items()) if c}


def verify_basis(B, G, p):
    errs = []
    lts = [max(poly) for poly in B]
    for i, poly in enumerate(B):
        lt = lts[i]
        if poly.get(lt) != 1:
            errs.append("basis element not monic")
        for exp in poly:
            for j, lt2 in enumerate(lts):
                if j != i and divides(lt2, exp):
                    errs.append("basis not reduced")
        for j, lt2 in enumerate(lts):
            if j != i and divides(lt2, lt):
                errs.append("basis not minimal")
    info = [binfo(lts[i], B[i]) for i in range(len(B))]
    for g in G:
        if reduce_poly(g, info, p):
            errs.append("input G_i does not reduce to 0")
    spair_total = 0
    spair_reduced = 0
    product_pairs = 0
    for i in range(len(B)):
        for j in range(i):
            spair_total += 1
            if product_pair(lts[i], lts[j]):
                product_pairs += 1
                continue
            sp = spoly((lts[i], B[i]), (lts[j], B[j]),
                       lcm_code(lts[i], lts[j]), p)
            spair_reduced += 1
            if reduce_poly(sp, info, p):
                errs.append("S-pair does not reduce to 0")
    return errs, spair_total, spair_reduced, product_pairs, lts


GENERIC_DEGS = [4, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 10]
GENERIC_NUM = {0: 1, 4: -3, 8: 3, 12: -1}


def main():
    t0 = time.time()
    p, a, b, r, mult = P, A, B, R, MULT
    violations = []
    cert_errs, point_count, disc = certify_curve(p, a, b, r)
    violations.extend(cert_errs)

    pts = enumerate_points(p, a, b)
    if len(pts) != 81:
        violations.append(f"expected 81 on-curve x values, found {len(pts)}")
    on_curve_x = {x for x, y in pts}
    if len(pts) != (r - 1) // 2:
        violations.append("on-curve x count != (r-1)/2")

    triples = []
    for (x, y) in pts:
        Q = (x, y)
        if (y * y - (x * x * x + a * x + b)) % p != 0:
            violations.append(f"point {Q} not on curve")
        Q2 = ec_add(Q, Q, a, p)
        Q3 = ec_add(Q2, Q, a, p)
        if Q2 is None or Q3 is None:
            violations.append(f"Q={Q}: 2Q or 3Q is O")
            continue
        if ec_mul(2, Q, a, p) != Q2 or ec_mul(3, Q, a, p) != Q3:
            violations.append(f"Q={Q}: scalar multiplication mismatch")
        if ec_mul(r, Q, a, p) is not None:
            violations.append(f"Q={Q}: [r]Q != O")
        for Pt in (Q2, Q3):
            if (Pt[1] * Pt[1] - (Pt[0] ** 3 + a * Pt[0] + b)) % p != 0:
                violations.append(f"Q={Q}: multiple off curve")
            if ec_mul(r, Pt, a, p) is not None:
                violations.append(f"Q={Q}: [r](multiple) != O")
        trip = (Q[0], Q2[0], Q3[0])
        if len(set(trip)) != 3:
            violations.append(f"Q={Q}: triple entries not distinct")
        if not all(xq in on_curve_x for xq in trip):
            violations.append(f"Q={Q}: triple entry off curve")
        triples.append((Q, trip))

    # exact tilde_S_4 interpolation for all 81 on-curve x_Q values
    samples, invM, check = build_interpolation_matrix(p, a, b, on_curve_x)
    coeffs = {}
    residual_checks = 0
    deg5_checks = 0
    e34_checks = 0
    for xq in sorted(on_curve_x):
        c = interpolate_s4(xq, a, b, p, samples, invM)
        coeffs[xq] = c
        deg5_checks += 1
        if any(v for v, (i, j, k) in zip(c, MONS) if i + j + k == 5):
            violations.append(f"xq={xq}: degree-5 part nonzero")
        e34_checks += 1
        if c[MON_INDEX[(0, 0, 4)]] % p != 1:
            violations.append(f"xq={xq}: e3^4 coefficient != 1")
        for x1, x2, x3, e1, e2, e3 in check:
            residual_checks += 1
            if eval_tilde(c, e1, e2, e3, p) != resultant_s4(x1, x2, x3, xq, a, b, p):
                violations.append(f"xq={xq}: residual mismatch")

    # Groebner bases and Hilbert numerators for all 81 triples
    total_spair = 0
    total_spair_red = 0
    total_product = 0
    systems = []
    for (Q, trip) in triples:
        G = []
        for xq in trip:
            g = {}
            for co, (i, j, k) in zip(coeffs[xq], MONS):
                if not co:
                    continue
                d = i + j + k
                if d > 4:
                    violations.append(f"Q={Q} xq={xq}: nonzero degree-5 coefficient")
                    continue
                g[enc(i, j, k, 4 - d)] = co % p
            G.append(g)
        basis_red = groebner_reduced(G, p)
        errs, st, sr, pp, lts_codes = verify_basis(basis_red, G, p)
        total_spair += st
        total_spair_red += sr
        total_product += pp
        violations.extend(f"Q={Q} triple={trip}: {e}" for e in errs)
        lts = [dec(m) for m in lts_codes]
        # lts_codes is already sorted descending in grevlex; keep exact order
        numer = hilbert_numerator(lts)
        degs = sorted(sum(t) for t in lts)
        systems.append({
            'Q': [Q[0], Q[1]],
            'triple': list(trip),
            'triple_distinct': len(set(trip)) == 3,
            'gb_size': len(basis_red),
            'gb_degrees': degs,
            'leading_monomials': [list(t) for t in lts],
            'gb_term_counts': [len(poly) for poly in basis_red],
            'hilbert_numerator': {str(d): c for d, c in numer.items()},
            'numerator_generic_CI': numer == GENERIC_NUM,
            'degree_multiset_generic_17': degs == GENERIC_DEGS,
            'size_17': len(basis_red) == 17,
            'lm_generic_A': tuple(lts) == LM_A,
        })

    generic_num_count = sum(1 for s in systems if s['numerator_generic_CI'])
    size_counts = {}
    for s in systems:
        k = str(s['gb_size'])
        size_counts[k] = size_counts.get(k, 0) + 1
    exceptions = [s for s in systems if s['gb_size'] != 17]
    exception_xQ = sorted({s['Q'][0] for s in exceptions})
    exception_triples = [s['triple'] for s in exceptions]

    # order-3 automorphism phi(x,y) = (42x mod 139, y)
    if (mult * mult + mult + 1) % p != 0:
        violations.append("42^2+42+1 != 0 mod 139")
    if pow(mult, 3, p) != 1:
        violations.append("42^3 != 1 mod 139")
    for x, y in pts:
        nx = mult * x % p
        if (y * y - (nx ** 3 + a * nx + b)) % p != 0:
            violations.append(f"automorphism does not preserve curve at x={x}")
    unassigned = set(on_curve_x)
    orbits = []
    while unassigned:
        x0 = min(unassigned)
        orb = []
        cur = x0
        while cur not in orb:
            orb.append(cur)
            cur = mult * cur % p
        if cur != x0:
            violations.append(f"orbit starting at x={x0} not closed: {orb}")
        for x in orb:
            unassigned.discard(x)
        orbits.append(sorted(orb))
    orbit_sizes = {}
    for orb in orbits:
        orbit_sizes[len(orb)] = orbit_sizes.get(len(orb), 0) + 1
    y_by_x = {x: y for x, y in pts}
    orbit_y_constant = True
    for orb in orbits:
        ys = {y_by_x[x] for x in orb}
        if len(ys) != 1:
            orbit_y_constant = False
            violations.append(f"canonical y not constant on orbit {orb}")
    trip_by_x = {s['Q'][0]: tuple(s['triple']) for s in systems}
    equivariant = True
    equivariance_checks = 0
    for x in sorted(on_curve_x):
        src = trip_by_x[x]
        dst_expected = tuple((mult * v) % p for v in src)
        dst_actual = trip_by_x[(mult * x) % p]
        equivariance_checks += 1
        if dst_expected != dst_actual:
            equivariant = False
            violations.append(f"triples not phi-equivariant at x={x}")

    exception_set = set(exception_xQ)
    orbit_closure_ok = all((mult * x) % p in exception_set for x in exception_set)
    orbit_sizes_ok = all(len({x, (mult * x) % p, (mult * mult * x) % p}) == 3
                         for x in exception_set)
    exception_is_union_of_orbits = orbit_closure_ok and orbit_sizes_ok
    exception_orbits = []
    seen = set()
    for x in exception_xQ:
        if x in seen:
            continue
        orb = sorted({x, (mult * x) % p, (mult * mult * x) % p})
        seen.update(orb)
        exception_orbits.append(orb)

    lm_groups = {}
    for s in systems:
        key = tuple(tuple(m) for m in s['leading_monomials'])
        lm_groups.setdefault(key, []).append(s['Q'][0])
    lm_group_sizes = sorted((len(v) for v in lm_groups.values()), reverse=True)
    dominant_size = lm_group_sizes[0] if lm_group_sizes else 0
    lm_variant_xQ = [sorted(v) for k, v in sorted(lm_groups.items(),
                    key=lambda kv: (-len(kv[1]), kv[0]))
                    if len(v) < dominant_size]
    lm_group_records = [
        {'count': len(v), 'xQ': sorted(v),
         'leading_monomials': [list(m) for m in k]}
        for k, v in sorted(lm_groups.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    ]
    # orbit-level LM homogeneity
    orbit_lm_consistent = True
    for orb in orbits:
        sets = {tuple(tuple(m) for m in s['leading_monomials'])
                for s in systems if s['Q'][0] in orb}
        if len(sets) != 1:
            orbit_lm_consistent = False
            violations.append(f"orbit {orb} has mixed leading-monomial sets")

    runtime = round(time.time() - t0, 2)
    summary = {
        'ok': not violations,
        'p': p, 'a': a, 'b': b, 'r': r,
        'discriminant_mod_p': disc,
        'point_count': point_count,
        'affine_x_count': len(pts),
        'triples': len(systems),
        'all_triples_distinct_entries': all(s['triple_distinct'] for s in systems),
        'generic_numerator_count': generic_num_count,
        'gb_size_counts': size_counts,
        'generic_size_17_count': size_counts.get('17', 0),
        'exception_count': len(exceptions),
        'exception_xQ': exception_xQ,
        'exception_triples': exception_triples,
        'exception_degree_multisets': [s['gb_degrees'] for s in exceptions],
        'exception_hilbert_numerators': [s['hilbert_numerator'] for s in exceptions],
        'exception_orbits': exception_orbits,
        'exception_is_union_of_orbits': exception_is_union_of_orbits,
        'orbit_count': len(orbits),
        'orbit_sizes': {str(k): v for k, v in sorted(orbit_sizes.items())},
        'orbit_y_constant': orbit_y_constant,
        'orbit_lm_consistent': orbit_lm_consistent,
        'phi_multiplier': mult,
        'triple_equivariant': equivariant,
        'equivariance_checks': equivariance_checks,
        'deg5_unit_checks': deg5_checks,
        'e3_4_unit_checks': e34_checks,
        'residual_checks': residual_checks,
        'spair_total': total_spair,
        'spair_nonproduct_reduced': total_spair_red,
        'product_criterion_pairs': total_product,
        'distinct_leading_monomial_sets': len(lm_groups),
        'leading_monomial_set_counts': lm_group_sizes,
        'leading_monomial_variant_xQ': lm_variant_xQ,
        'leading_monomial_groups': lm_group_records,
        'violations': violations[:20],
        'runtime_s': runtime,
    }
    out = {'summary': summary, 'systems': systems}

    res_path = 'results_t10951.json'
    if os.path.exists(res_path):
        try:
            stored = json.load(open(res_path))
            if stored.get('systems') != systems:
                violations.append('stored results systems mismatch')
        except Exception as exc:
            violations.append(f'stored results unreadable: {exc}')
    else:
        with open(res_path, 'w') as f:
            json.dump(out, f, indent=1)
    summary['ok'] = not violations
    summary['violations'] = violations[:20]

    compact = {
        'ok': summary['ok'],
        'p': p,
        'a': a,
        'b': b,
        'r': r,
        'affine_x_count': len(pts),
        'triples': len(systems),
        'generic_numerator_count': generic_num_count,
        'generic_size_17_count': size_counts.get('17', 0),
        'exception_count': len(exceptions),
        'exception_xQ': exception_xQ,
        'exception_orbits': exception_orbits,
        'exception_is_union_of_orbits': exception_is_union_of_orbits,
        'triple_equivariant': equivariant,
        'orbit_count': len(orbits),
        'orbit_sizes': summary['orbit_sizes'],
        'residual_checks': residual_checks,
        'spair_nonproduct_reduced': total_spair_red,
        'distinct_leading_monomial_sets': len(lm_groups),
        'leading_monomial_set_counts': lm_group_sizes,
        'leading_monomial_variant_xQ': lm_variant_xQ,
        'violations': violations[:20],
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(compact, sort_keys=True))
    if violations:
        print('VIOLATIONS: ' + json.dumps(violations[:20]))
    return 0 if not violations else 1


if __name__ == '__main__':
    sys.exit(main())

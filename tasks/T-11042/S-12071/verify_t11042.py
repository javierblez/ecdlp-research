#!/usr/bin/env python3
"""T-11042: Arithmetic-triple censuses on two prime-order j=0 curves.

Pure standard-library, deterministic verifier.  It covers:
  C1: E/F_241: y^2 = x^3 + 13 (a=0, b=13, r=211, omega=15);
  C2: E/F_283: y^2 = x^3 + 3  (a=0, b=3,  r=277, omega=44).

For each curve it:
  1. Certifies p and r prime, nonsingularity, exact Legendre point count
     #E(F_p) = r, and the Hasse bound.
  2. Enumerates every affine on-curve x-value with canonical smaller y and
     forms every arithmetic triple (x(Q), x(2Q), x(3Q)), checking on-curve
     membership, distinct entries, [r]Q = O, and exact scalar-multiple agreement.
  3. Verifies the quadratic S_3 root identity on random point pairs.
  4. Interpolates tilde_S_4(e1,e2,e3; x_Q) on the 56 monomials of total degree
     <= 5 from exact quadratic resultants Res_X(S_3(x1,x2,X),S_3(x3,x_Q,X)),
     checks that degree-5 coefficients vanish and the e3^4 coefficient is 1,
     and checks fresh direct-resultant residuals for every x_Q.
  5. Tests the order-3 automorphism x -> omega*x (omega=39 mod 223,
     omega=94 mod 229), partitions on-curve x-values into complete orbits of
     size 3, checks constant canonical y, and checks triple equivariance.
  6. Computes the reduced grevlex (e1>e2>e3>h) Groebner basis and exact
     Hilbert numerator for one representative per automorphism orbit (the
     ideals of orbit peers are diagonal variable scalings of the representative
     ideal; the coefficient scaling relation is checked for every x_Q).  This
     is enough to certify all triples because diagonal variable scaling with
     nonzero constants preserves grevlex exponent comparisons.
  7. Independently verifies each representative reduced basis: monicity,
     reducedness, minimality, reduction of all three inputs to zero, and
     reduction to zero of every non-product-criterion S-pair.
  8. Records for every triple: basis size, degree multiset, leading monomials,
     and Hilbert numerator; groups triples by exact leading-monomial class;
     reports all size!=17 exceptions and distinct LM classes with complete
     order-3 orbit decompositions; and checks exact recurrence of the prior
     size-16 LM_D set and size-18 LM_E set from S-11954.

Prints ECDLP_RESULT_JSON as the final stdout line; exits 0 iff all checks pass.
"""
import heapq
import json
import math
import os
import sys
import time

# Monomials e1^i e2^j e3^k with i+j+k <= 5 (56 terms).
MONS = [(i, j, d - i - j) for d in range(6)
        for i in range(d + 1) for j in range(d - i + 1)]
MON_INDEX = {m: idx for idx, m in enumerate(MONS)}
assert len(MONS) == 56

# Packed grevlex key for variables e1 > e2 > e3 > h.
CC = 64
BASE = 256
BIAS = CC * (BASE * BASE + BASE + 1)


def enc(i, j, k, l):
    return ((i + j + k + l) << 24) | ((CC - l) << 16) | ((CC - k) << 8) | (CC - j)


def dec(e):
    d = e >> 24
    l = CC - ((e >> 16) & 255)
    k = CC - ((e >> 8) & 255)
    j = CC - (e & 255)
    return (d - l - k - j, j, k, l)


def msum(e):
    return (e >> 24) + ((e >> 16) & 255) + ((e >> 8) & 255) + (e & 255)


def divides(lt, ex):
    return (((lt >> 16) & 255) >= ((ex >> 16) & 255) and
            ((lt >> 8) & 255) >= ((ex >> 8) & 255) and
            (lt & 255) >= (ex & 255) and
            msum(lt) <= msum(ex))


def lcm_code(a, b):
    i1, j1, k1, l1 = dec(a)
    i2, j2, k2, l2 = dec(b)
    return enc(max(i1, i2), max(j1, j2), max(k1, k2), max(l1, l2))


def product_pair(a, b):
    f1 = (a >> 16) & 255
    f2 = (b >> 16) & 255
    if f1 < CC and f2 < CC:
        return False
    g1 = (a >> 8) & 255
    g2 = (b >> 8) & 255
    if g1 < CC and g2 < CC:
        return False
    h1 = a & 255
    h2 = b & 255
    if h1 < CC and h2 < CC:
        return False
    return msum(a) == 3 * CC or msum(b) == 3 * CC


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
        errs.append(f"p={p} not prime")
    if not is_prime(r):
        errs.append(f"r={r} not prime")
    disc = (4 * a ** 3 + 27 * b ** 2) % p
    if disc == 0:
        errs.append("singular curve")
    cnt = p + 1 + sum(legendre(x * x * x + a * x + b, p) for x in range(p))
    if cnt != r:
        errs.append(f"point count {cnt} != r={r}")
    if abs(r - (p + 1)) > 2 * math.isqrt(p) + 1:
        errs.append("Hasse bound violation")
    return errs, disc, cnt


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
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def enumerate_pts(p, a, b):
    pts = []
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            continue
        if legendre(v, p) != 1:
            continue
        if p % 4 == 3:
            y = pow(v, (p + 1) // 4, p)
        else:
            y = None
            for cand in range(p):
                if cand * cand % p == v:
                    y = cand
                    break
        if y is None or y * y % p != v:
            raise RuntimeError("square root failure")
        pts.append((x, min(y, p - y)))
    return pts


def s3_coeffs(u, v, a, b, p):
    A = (u - v) ** 2 % p
    B = (-2 * ((u + v) * (u * v + a) + 2 * b)) % p
    C = ((u * v - a) ** 2 - 4 * b * (u + v)) % p
    return A, B, C


def resultant_s4(x1, x2, x3, xq, a, b, p):
    A, B, C = s3_coeffs(x1, x2, a, b, p)
    D, E, F = s3_coeffs(x3, xq, a, b, p)
    return ((A * F - C * D) ** 2 - (A * E - B * D) * (B * F - C * E)) % p


def monomial_row(e1, e2, e3, p):
    p1 = [1] * 6
    p2 = [1] * 6
    p3 = [1] * 6
    for t in range(1, 6):
        p1[t] = p1[t - 1] * e1 % p
        p2[t] = p2[t - 1] * e2 % p
        p3[t] = p3[t - 1] * e3 % p
    return [p1[i] * p2[j] % p * p3[k] % p for i, j, k in MONS]


def build_interpolation_data(p, a, b, on_curve_x):
    rng = LCG(1103700 + 137 * p)
    rows = []
    samples = []
    seen = set()
    while len(rows) < 56:
        x1 = rng.rand(p)
        x2 = rng.rand(p)
        x3 = rng.rand(p)
        if x3 in on_curve_x or x1 == x2 or x1 == x3 or x2 == x3:
            continue
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
        e3 = x1 * x2 * x3 % p
        key = (e1, e2, e3)
        if key in seen:
            continue
        seen.add(key)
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
        inv = pow(M[col][col], p - 2, p)
        M[col] = [(v * inv) % p for v in M[col]]
        Mc = M[col]
        for rr in range(n):
            if rr != col and M[rr][col]:
                f = M[rr][col]
                Mr = M[rr]
                M[rr] = [(Mr[j] - f * Mc[j]) % p for j in range(2 * n)]
    invM = [row[n:] for row in M]
    checks = []
    seen2 = set()
    while len(checks) < 6:
        x1 = rng.rand(p)
        x2 = rng.rand(p)
        x3 = rng.rand(p)
        if x3 in on_curve_x or x1 == x2 or x1 == x3 or x2 == x3:
            continue
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
        e3 = x1 * x2 * x3 % p
        key = (e1, e2, e3)
        if key in seen or key in seen2:
            continue
        seen2.add(key)
        checks.append((x1, x2, x3, e1, e2, e3))
    return samples, invM, checks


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
    for co, (i, j, k) in zip(coeffs, MONS):
        total += co * p1[i] % p * p2[j] % p * p3[k]
    return total % p


# ---------- Groebner basis and Hilbert numerator ----------

def add_scaled(dst, src, factor, shift, p):
    for m, c in src.items():
        key = m + shift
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
    inv = pow(lc, p - 2, p)
    return {m: (c * inv) % p for m, c in poly.items()}, lt


def basis_info(lt, poly):
    fl = (lt >> 16) & 255
    fk = (lt >> 8) & 255
    fj = lt & 255
    sl = (lt >> 24) + fl + fk + fj
    return (lt, poly, fl, fk, fj, sl)


class Reducer:
    def __init__(self, infos, p):
        self.infos = infos
        self.p = p
        self.cache = {}

    def reduce(self, poly):
        work = dict(poly)
        rem = {}
        p = self.p
        infos = self.infos
        cache = self.cache
        while work:
            exp = max(work)
            coeff = work[exp]
            got = cache.get(exp, -1)
            if got == -1:
                fex_l = (exp >> 16) & 255
                fex_k = (exp >> 8) & 255
                fex_j = exp & 255
                sex = (exp >> 24) + fex_l + fex_k + fex_j
                got = None
                for idx in range(len(infos)):
                    lt, b, fl, fk, fj, sl = infos[idx]
                    if fl >= fex_l and fk >= fex_k and fj >= fex_j and sl <= sex:
                        got = idx
                        break
                cache[exp] = got
            if got is None:
                rem[exp] = coeff
                del work[exp]
                continue
            lt, b = infos[got][0], infos[got][1]
            add_scaled(work, b, (-coeff) % p, exp - lt, p)
            if work.get(exp) == 0:
                del work[exp]
        return rem


def spoly(b1, b2, lc, p):
    lt1, p1 = b1
    lt2, p2 = b2
    out = {}
    add_scaled(out, p1, 1, lc - lt1, p)
    add_scaled(out, p2, p - 1, lc - lt2, p)
    return out


def groebner_reduced(G, p):
    basis = []
    infos = []
    for g in G:
        if not g:
            continue
        g, lt = make_monic(dict(g), p)
        basis.append((lt, g))
        infos.append(basis_info(lt, g))
    heap = []
    counter = 0
    for j in range(len(basis)):
        for i in range(j):
            lc = lcm_code(basis[i][0], basis[j][0])
            heapq.heappush(heap, (lc >> 24, counter, lc, i, j))
            counter += 1
    red = Reducer(infos, p)
    while heap:
        _, _, lc, i, j = heapq.heappop(heap)
        if product_pair(basis[i][0], basis[j][0]):
            continue
        r = red.reduce(spoly(basis[i], basis[j], lc, p))
        if r:
            r, lt = make_monic(r, p)
            new = len(basis)
            basis.append((lt, r))
            infos.append(basis_info(lt, r))
            red.cache = {}
            for k in range(new):
                lkc = lcm_code(basis[k][0], lt)
                heapq.heappush(heap, (lkc >> 24, counter, lkc, k, new))
                counter += 1
    while True:
        changed = False
        lts = [b[0] for b in basis]
        for i in range(len(basis)):
            if any(i != j and divides(lts[j], lts[i]) for j in range(len(basis))):
                del basis[i]
                changed = True
                break
        if not changed:
            break
    out = []
    for i, (lt, b) in enumerate(basis):
        info = [basis_info(lt2, b2) for j, (lt2, b2) in enumerate(basis) if j != i]
        rr = Reducer(info, p)
        r = rr.reduce(b)
        r, _ = make_monic(r, p)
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
            v = ndp.get(nm, 0) - c
            if v:
                ndp[nm] = v
            else:
                ndp.pop(nm, None)
        dp = ndp
    num = {}
    for m, c in dp.items():
        d = sum(m)
        num[d] = num.get(d, 0) + c
    return {d: c for d, c in sorted(num.items()) if c}


def verify_reduced_basis(B, G, p):
    errs = []
    lts = [max(poly) for poly in B]
    for i, poly in enumerate(B):
        lt = lts[i]
        if poly.get(lt) != 1:
            errs.append("basis element not monic")
        for ex in poly:
            for j, lt2 in enumerate(lts):
                if j != i and divides(lt2, ex):
                    errs.append("basis not reduced")
        for j, lt2 in enumerate(lts):
            if j != i and divides(lt2, lt):
                errs.append("basis not minimal")
    infos = [basis_info(lts[i], B[i]) for i in range(len(B))]
    red = Reducer(infos, p)
    for g in G:
        if red.reduce(g):
            errs.append("input does not reduce to zero")
    total_pairs = nonproduct = product = 0
    for i in range(len(B)):
        for j in range(i):
            total_pairs += 1
            if product_pair(lts[i], lts[j]):
                product += 1
                continue
            nonproduct += 1
            sp = spoly((lts[i], B[i]), (lts[j], B[j]),
                       lcm_code(lts[i], lts[j]), p)
            if red.reduce(sp):
                errs.append("non-product S-pair does not reduce to zero")
    return errs, total_pairs, nonproduct, product, lts


GENERIC_DEGREES = [4, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 10]
GENERIC_NUM_INT = {0: 1, 4: -3, 8: 3, 12: -1}
LM_A = ((0, 0, 10, 0), (1, 0, 8, 0), (0, 1, 8, 0), (2, 0, 6, 0),
        (1, 1, 6, 0), (0, 2, 6, 0), (3, 0, 4, 0), (2, 1, 4, 0),
        (1, 2, 4, 0), (0, 3, 4, 0), (1, 3, 2, 0), (0, 4, 2, 0),
        (1, 4, 0, 0), (0, 5, 0, 0), (4, 0, 0, 0), (3, 1, 0, 0),
        (2, 2, 0, 0))
# Exact prior size-16 LM_D set from S-11954 (p=211 b=2), checked for recurrence.
LM_D_PRIOR = ((0, 0, 10, 0), (1, 0, 8, 0), (0, 1, 8, 0), (2, 0, 6, 0),
              (1, 1, 6, 0), (0, 2, 6, 0), (3, 0, 4, 0), (2, 1, 4, 0),
              (1, 2, 4, 0), (0, 3, 4, 0), (2, 2, 2, 0), (1, 3, 2, 0),
              (2, 3, 0, 0), (4, 0, 0, 0), (3, 1, 0, 0), (0, 4, 0, 0))
# Exact prior size-18 LM_E set from S-11954 (p=211 b=2), checked for recurrence.
LM_E_PRIOR = ((0, 0, 10, 0), (1, 0, 8, 0), (0, 1, 8, 0), (2, 0, 6, 0),
              (1, 1, 6, 0), (0, 2, 6, 0), (3, 0, 4, 0), (2, 1, 4, 0),
              (1, 2, 4, 0), (0, 3, 4, 0), (0, 6, 0, 0), (0, 5, 1, 0),
              (0, 4, 2, 0), (1, 4, 0, 0), (1, 3, 1, 0), (4, 0, 0, 0),
              (3, 1, 0, 0), (2, 2, 0, 0))
# Prior p=163 b=2 class LM_B from S-11868, retained for comparison only.
LM_B_163_B2 = ((1, 0, 8, 0), (0, 0, 9, 0), (2, 0, 6, 0), (1, 1, 6, 0),
               (0, 2, 6, 0), (3, 0, 4, 0), (2, 1, 4, 0), (1, 2, 4, 0),
               (0, 3, 4, 0), (1, 3, 2, 0), (0, 4, 2, 0), (1, 4, 0, 0),
               (0, 5, 0, 0), (4, 0, 0, 0), (3, 1, 0, 0), (2, 2, 0, 0))


def run_curve(name, p, a, b, r, mult):
    t0 = time.time()
    violations = []
    cert_errs, disc, point_count = certify_curve(p, a, b, r)
    violations.extend(cert_errs)

    pts = enumerate_pts(p, a, b)
    on_curve_x = {x for x, y in pts}
    if len(pts) != (r - 1) // 2:
        violations.append(f"affine x count {len(pts)} != (r-1)/2")

    # Independent S_3 root checks for random point pairs.
    rng = LCG(20270101 + p)
    s3_checks = 0
    for _ in range(20):
        P1 = pts[rng.rand(len(pts))]
        P2 = pts[rng.rand(len(pts))]
        if P1[0] == P2[0] or P1[1] == (p - P2[1]) % p:
            continue
        A, B, C = s3_coeffs(P1[0], P2[0], a, b, p)
        negP2 = (P2[0], (-P2[1]) % p)
        for R in (ec_add(P1, P2, a, p), ec_add(P1, negP2, a, p)):
            if R is not None:
                xR = R[0]
                if (A * xR * xR + B * xR + C) % p != 0:
                    violations.append("S3 root identity failed")
                s3_checks += 1

    # All arithmetic triples.
    triples = []
    y_by_x = {x: y for x, y in pts}
    for x in sorted(on_curve_x):
        Q = (x, y_by_x[x])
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
        if not all(v in on_curve_x for v in trip):
            violations.append(f"Q={Q}: triple entry off curve")
        triples.append((Q, trip))
    triple_by_x = {Q[0]: trip for Q, trip in triples}

    # Exact tilde_S_4 interpolation for every on-curve x_Q.
    samples, invM, checks = build_interpolation_data(p, a, b, on_curve_x)
    coeffs = {}
    deg5_checks = e34_checks = residual_checks = 0
    for xq in sorted(on_curve_x):
        c = interpolate_s4(xq, a, b, p, samples, invM)
        coeffs[xq] = c
        deg5_checks += 1
        if any(v for v, (i, j, k) in zip(c, MONS) if i + j + k == 5):
            violations.append(f"x_Q={xq}: degree-5 part nonzero")
        e34_checks += 1
        if c[MON_INDEX[(0, 0, 4)]] % p != 1:
            violations.append(f"x_Q={xq}: e3^4 coefficient != 1")
        for x1, x2, x3, e1, e2, e3 in checks:
            residual_checks += 1
            if eval_tilde(c, e1, e2, e3, p) != resultant_s4(x1, x2, x3, xq, a, b, p):
                violations.append(f"x_Q={xq}: residual mismatch")

    # Order-3 automorphism and orbits.
    if (mult * mult + mult + 1) % p != 0 or pow(mult, 3, p) != 1:
        violations.append("order-3 multiplier invalid")
    for x, y in pts:
        nx = mult * x % p
        if (y * y - (nx ** 3 + a * nx + b)) % p != 0:
            violations.append(f"automorphism fails curve at x={x}")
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
            violations.append(f"orbit from x={x0} not closed")
        for x in orb:
            unassigned.discard(x)
        if len(orb) != 3:
            violations.append(f"orbit {orb} does not have size 3")
        orbits.append(sorted(orb))
    orbit_y_constant = True
    for orb in orbits:
        if len({y_by_x[x] for x in orb}) != 1:
            orbit_y_constant = False
            violations.append(f"canonical y not constant on orbit {orb}")
    equivariance_checks = 0
    triple_equivariant = True
    for x in sorted(on_curve_x):
        expected = tuple((mult * v) % p for v in triple_by_x[x])
        actual = triple_by_x[(mult * x) % p]
        equivariance_checks += 1
        if expected != actual:
            triple_equivariant = False
            violations.append(f"triple not equivariant at x={x}")

    # Coefficient-level diagonal scaling relation for tilde_S_4:
    # c[omega*xq](i,j,k) = c[xq](i,j,k) * omega^(-(i+2j)) mod p.
    scaling_relation_ok = True
    scaling_coeff_checks = 0
    for xq in sorted(on_curve_x):
        nx = (mult * xq) % p
        for idx, (i, j, k) in enumerate(MONS):
            scaling_coeff_checks += 1
            expected = coeffs[xq][idx] * pow(mult, (-(i + 2 * j)) % 3, p) % p
            if coeffs[nx][idx] != expected:
                scaling_relation_ok = False
                violations.append(f"scaling relation fails x_Q={xq} monomial={(i, j, k)}")
                break
        if not scaling_relation_ok:
            break

    # Reduced Groebner basis for one representative per orbit.
    orbit_by_x = {}
    for orb in orbits:
        for x in orb:
            orbit_by_x[x] = orb
    rep_metrics = {}
    rep_systems = []
    total_pairs = total_nonproduct = total_product = 0
    gb_runtime = 0.0
    for orb in orbits:
        xq = orb[0]
        t1 = time.time()
        tt = triple_by_x[xq]
        G = []
        for val in tt:
            g = {}
            for co, (i, j, k) in zip(coeffs[val], MONS):
                if co:
                    g[enc(i, j, k, 4 - i - j - k)] = co % p
            G.append(g)
        B = groebner_reduced(G, p)
        errs, st, sn, sp, lts_codes = verify_reduced_basis(B, G, p)
        total_pairs += st
        total_nonproduct += sn
        total_product += sp
        violations.extend(f"x_Q={xq}: {e}" for e in errs)
        lts = [dec(m) for m in lts_codes]
        numer_int = hilbert_numerator(lts)
        numer = {str(d): c for d, c in numer_int.items()}
        degs = sorted(sum(t) for t in lts)
        rec = {
            'orbit_rep_xQ': xq,
            'orbit': list(orb),
            'triple': list(tt),
            'gb_size': len(B),
            'gb_degrees': degs,
            'leading_monomials': [list(t) for t in lts],
            'hilbert_numerator': numer,
            'numerator_generic_CI': numer_int == GENERIC_NUM_INT,
            'degree_multiset_generic_17': degs == GENERIC_DEGREES,
            'size_17': len(B) == 17,
            'lm_generic_A': tuple(lts) == LM_A,
            'term_counts': [len(poly) for poly in B],
        }
        rep_metrics[xq] = rec
        rep_systems.append(rec)
        gb_runtime += time.time() - t1

    # Record every triple, transferring certified orbit metrics.
    systems = []
    for Q, trip in triples:
        x = Q[0]
        orb = orbit_by_x[x]
        rep_x = orb[0]
        m = rep_metrics[rep_x]
        rec = {
            'Q': [Q[0], Q[1]],
            'triple': list(trip),
            'orbit': list(orb),
            'orbit_rep_xQ': rep_x,
            'is_orbit_rep': x == rep_x,
            'basis_certificate': ('buchberger_spair_verified' if x == rep_x
                                  else 'diagonal_scaling_transfer_verified'),
            'gb_size': m['gb_size'],
            'gb_degrees': m['gb_degrees'],
            'leading_monomials': m['leading_monomials'],
            'hilbert_numerator': m['hilbert_numerator'],
            'numerator_generic_CI': m['numerator_generic_CI'],
            'degree_multiset_generic_17': m['degree_multiset_generic_17'],
            'size_17': m['size_17'],
            'lm_generic_A': m['lm_generic_A'],
        }
        systems.append(rec)

    # Classify triples by exact leading-monomial set.
    lm_groups = {}
    for s in systems:
        key = tuple(tuple(m) for m in s['leading_monomials'])
        lm_groups.setdefault(key, []).append(s)
    lm_class_records = []
    for key, ss in sorted(lm_groups.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        orb_set = {}
        for s in ss:
            okey = tuple(s['orbit'])
            orb_set[okey] = sorted(s['orbit'])
        orb_list = sorted(orb_set.values())
        deg_uniq = sorted({tuple(s['gb_degrees']) for s in ss})
        num_uniq = sorted({tuple(sorted(s['hilbert_numerator'].items())) for s in ss})
        size_uniq = sorted({s['gb_size'] for s in ss})
        matches_b2 = set(key) == set(LM_B_163_B2)
        matches_lm_d = set(key) == set(LM_D_PRIOR)
        matches_lm_e = set(key) == set(LM_E_PRIOR)
        xq_in_class = {s['Q'][0] for s in ss}
        class_union_of_orbits = all(
            (all((x in xq_in_class) for x in orb) or
             all((x not in xq_in_class) for x in orb))
            for orb in orbits)
        lm_class_records.append({
            'leading_monomials': [list(t) for t in key],
            'is_generic_LM_A': key == LM_A,
            'matches_p163_b2_LM_B': matches_b2,
            'matches_prior_size16_LM_D': matches_lm_d,
            'matches_prior_size18_LM_E': matches_lm_e,
            'class_is_union_of_complete_order3_orbits': class_union_of_orbits,
            'triple_count': len(ss),
            'orbit_count': len(orb_list),
            'orbits': orb_list,
            'xQ_values': sorted(s['Q'][0] for s in ss),
            'triples': [s['triple'] for s in ss],
            'gb_sizes': size_uniq,
            'degree_multisets': [list(d) for d in deg_uniq],
            'hilbert_numerators': [dict(n) for n in num_uniq],
        })

    size_counts = {}
    for s in systems:
        k = str(s['gb_size'])
        size_counts[k] = size_counts.get(k, 0) + 1
    exceptions = [s for s in systems if s['gb_size'] != 17]
    exception_xQ = sorted({s['Q'][0] for s in exceptions})
    exception_triples = [s['triple'] for s in exceptions]
    exception_orbits = sorted({tuple(s['orbit']) for s in exceptions})
    exception_orbits = [list(o) for o in exception_orbits]
    exception_is_union = all(
        all((s['Q'][0] in exception_xQ) for s in systems if s['orbit'] == list(orb))
        for orb in exception_orbits)

    nonzero_num_other = sum(
        1 for s in systems
        if tuple(sorted((int(k), v) for k, v in s['hilbert_numerator'].items())) !=
        tuple(sorted(GENERIC_NUM_INT.items())))
    all_numerators_generic = (nonzero_num_other == 0)
    non_generic_classes = [c for c in lm_class_records
                           if not c['is_generic_LM_A']]
    non_generic_classes_union = all(
        c['class_is_union_of_complete_order3_orbits'] for c in lm_class_records)
    exceptions_union = (exception_is_union and
                        all(len(s['orbit']) == 3 for s in exceptions))
    lm_d_classes = [c for c in lm_class_records
                    if c['matches_prior_size16_LM_D']]
    lm_e_classes = [c for c in lm_class_records
                    if c['matches_prior_size18_LM_E']]

    runtime = round(time.time() - t0, 2)
    summary = {
        'ok': not violations,
        'name': name,
        'p': p, 'a': a, 'b': b, 'r': r,
        'discriminant_mod_p': disc,
        'point_count': point_count,
        'affine_x_count': len(pts),
        'triples': len(systems),
        'all_triples_distinct_entries': all(len(set(s['triple'])) == 3 for s in systems),
        'phi_multiplier': mult,
        'orbit_count': len(orbits),
        'orbit_sizes': {str(len(o)): sum(1 for oo in orbits if len(oo) == len(o))
                        for o in orbits},
        'orbit_y_constant': orbit_y_constant,
        'triple_equivariant': triple_equivariant,
        'equivariance_checks': equivariance_checks,
        'scaling_relation_verified_all_xQ': scaling_relation_ok,
        'scaling_relation_coeff_checks': scaling_coeff_checks,
        'groebner_representative_systems': len(rep_systems),
        's3_root_checks': s3_checks,
        'deg5_zero_checks': deg5_checks,
        'e3_4_unit_checks': e34_checks,
        'residual_checks': residual_checks,
        'spair_total': total_pairs,
        'spair_nonproduct_reduced': total_nonproduct,
        'product_criterion_pairs': total_product,
        'gb_size_counts': size_counts,
        'generic_size_17_count': size_counts.get('17', 0),
        'nonzero_numerator_other_than_generic_count': nonzero_num_other,
        'generic_numerator_count': len(systems) - nonzero_num_other,
        'exception_count': len(exceptions),
        'exception_xQ': exception_xQ,
        'exception_triples': exception_triples,
        'exception_orbits': exception_orbits,
        'exception_is_union_of_orbits': exception_is_union,
        'exceptions_complete_order3_orbits': exceptions_union,
        'all_numerators_equal_1mt4_cubed': all_numerators_generic,
        'all_lm_classes_union_of_complete_order3_orbits': non_generic_classes_union,
        'non_generic_lm_class_count': len(non_generic_classes),
        'exact_LM_D_recurred': len(lm_d_classes) > 0,
        'exact_LM_D_orbit_count': sum(c['orbit_count'] for c in lm_d_classes),
        'exact_LM_D_orbits': [o for c in lm_d_classes for o in c['orbits']],
        'exact_LM_E_recurred': len(lm_e_classes) > 0,
        'exact_LM_E_orbit_count': sum(c['orbit_count'] for c in lm_e_classes),
        'exact_LM_E_orbits': [o for c in lm_e_classes for o in c['orbits']],
        'exception_degree_multisets': [s['gb_degrees'] for s in exceptions],
        'exception_hilbert_numerators': [s['hilbert_numerator'] for s in exceptions],
        'distinct_leading_monomial_sets': len(lm_groups),
        'leading_monomial_group_counts': [len(v) for v in
                                          sorted(lm_groups.values(), key=len, reverse=True)],
        'leading_monomial_class_records': lm_class_records,
        'representative_systems': rep_systems,
        'violations': violations[:20],
    }
    return {'summary': summary, 'systems': systems}


def main():
    t_all = time.time()
    curves = [
        ('p241_b13', 241, 0, 13, 211, 15),
        ('p283_b3', 283, 0, 3, 277, 44),
    ]
    out = {}
    violations = []
    for name, p, a, b, r, mult in curves:
        print(f"Running {name}: F_{p}, y^2=x^3+{b}, r={r}", flush=True)
        rec = run_curve(name, p, a, b, r, mult)
        out[name] = rec
        violations.extend(f"{name}: {v}" for v in rec['summary']['violations'])
        print(f"  done {name}; "
              f"sizes={rec['summary']['gb_size_counts']}; "
              f"LM_classes={rec['summary']['distinct_leading_monomial_sets']}; "
              f"viol={len(rec['summary']['violations'])}", flush=True)

    overall_ok = not violations
    def curve_compact(name, p, a, b, r):
        sm = out[name]['summary']
        return {
            'p': p, 'a': a, 'b': b, 'r': r,
            'affine_x_count': sm['affine_x_count'],
            'triples': sm['triples'],
            'gb_size_counts': sm['gb_size_counts'],
            'exception_count': sm['exception_count'],
            'exception_orbits': sm['exception_orbits'],
            'exceptions_complete_order3_orbits':
                sm['exceptions_complete_order3_orbits'],
            'all_numerators_equal_1mt4_cubed':
                sm['all_numerators_equal_1mt4_cubed'],
            'all_lm_classes_union_of_complete_order3_orbits':
                sm['all_lm_classes_union_of_complete_order3_orbits'],
            'distinct_leading_monomial_sets':
                sm['distinct_leading_monomial_sets'],
            'exact_LM_D_recurred': sm['exact_LM_D_recurred'],
            'exact_LM_D_orbits': sm['exact_LM_D_orbits'],
            'exact_LM_E_recurred': sm['exact_LM_E_recurred'],
            'exact_LM_E_orbits': sm['exact_LM_E_orbits'],
            'lm_classes': [
                {
                    'is_generic_LM_A': c['is_generic_LM_A'],
                    'matches_prior_size16_LM_D': c['matches_prior_size16_LM_D'],
                    'matches_prior_size18_LM_E': c['matches_prior_size18_LM_E'],
                    'class_is_union_of_complete_order3_orbits':
                        c['class_is_union_of_complete_order3_orbits'],
                    'triple_count': c['triple_count'],
                    'orbit_count': c['orbit_count'],
                    'orbits': c['orbits'],
                    'gb_sizes': c['gb_sizes'],
                }
                for c in sm['leading_monomial_class_records']
            ],
        }
    out['summary'] = {
        'ok': overall_ok,
        'p241_b13': curve_compact('p241_b13', 241, 0, 13, 211),
        'p283_b3': curve_compact('p283_b3', 283, 0, 3, 277),
        'violations': violations[:20],
    }
    out['summary']['ok'] = not violations

    res_path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                            'results_t11042.json')
    try:
        with open(res_path, 'w') as f:
            json.dump(out, f, separators=(',', ':'))
    except OSError:
        pass

    compact = {
        'ok': out['summary']['ok'],
        'violations_count': len(out['summary']['violations']),
        'violations_text': ' | '.join(out['summary']['violations']),
    }
    for cname in ('p241_b13', 'p283_b3'):
        x = out['summary'][cname]
        cp = cname
        for key in ('p', 'a', 'b', 'r', 'affine_x_count', 'triples'):
            compact[f'{cp}_{key}'] = x[key]
        compact[f'{cp}_gb_size_counts'] = ','.join(
            f'{k}:{v}' for k, v in sorted(x['gb_size_counts'].items()))
        compact[f'{cp}_exception_count'] = x['exception_count']
        compact[f'{cp}_exception_orbits'] = json.dumps(
            x['exception_orbits'], separators=(',', ':'))
        compact[f'{cp}_exceptions_complete_order3_orbits'] = (
            x['exceptions_complete_order3_orbits'])
        compact[f'{cp}_all_numerators_equal_1mt4_cubed'] = (
            x['all_numerators_equal_1mt4_cubed'])
        compact[f'{cp}_all_lm_classes_union_of_complete_order3_orbits'] = (
            x['all_lm_classes_union_of_complete_order3_orbits'])
        compact[f'{cp}_distinct_leading_monomial_sets'] = (
            x['distinct_leading_monomial_sets'])
        compact[f'{cp}_exact_LM_D_recurred'] = x['exact_LM_D_recurred']
        compact[f'{cp}_exact_LM_D_orbits'] = json.dumps(
            x['exact_LM_D_orbits'], separators=(',', ':'))
        compact[f'{cp}_exact_LM_E_recurred'] = x['exact_LM_E_recurred']
        compact[f'{cp}_exact_LM_E_orbits'] = json.dumps(
            x['exact_LM_E_orbits'], separators=(',', ':'))
        for ci, c in enumerate(x['lm_classes']):
            lp = f'{cp}_lmclass{ci}'
            compact[f'{lp}_is_generic_LM_A'] = c['is_generic_LM_A']
            compact[f'{lp}_matches_prior_size16_LM_D'] = (
                c['matches_prior_size16_LM_D'])
            compact[f'{lp}_matches_prior_size18_LM_E'] = (
                c['matches_prior_size18_LM_E'])
            compact[f'{lp}_class_is_union_of_complete_order3_orbits'] = (
                c['class_is_union_of_complete_order3_orbits'])
            compact[f'{lp}_triple_count'] = c['triple_count']
            compact[f'{lp}_orbit_count'] = c['orbit_count']
            compact[f'{lp}_gb_sizes'] = ','.join(
                str(v) for v in c['gb_sizes'])
            compact[f'{lp}_orbits'] = json.dumps(
                c['orbits'], separators=(',', ':'))
    print('ECDLP_RESULT_JSON: ' + json.dumps(compact, sort_keys=True))
    if violations:
        print('VIOLATIONS: ' + json.dumps(violations[:20]))
    return 0 if not violations else 1


if __name__ == '__main__':
    sys.exit(main())

#!/usr/bin/env python3
"""T-10923: exhaustive arithmetic-triple census on E/F_127: y^2 = x^3 + 3.

Pure standard-library, deterministic verifier.  It:
  1. Certifies p=127, r=127 prime, nonsingular curve, exact group order 127.
  2. Enumerates all 63 affine on-curve x values, choosing the smaller root y
     for each x, and computes Q, 2Q, 3Q by exact affine elliptic-curve
     arithmetic.  It verifies the 63 triples (x(Q), x(2Q), x(3Q)) have three
     distinct entries and that [127]Q = O for every Q.
  3. For every needed x_Q value, interpolates the symmetrized fourth Semaev
     polynomial tilde_S_4(e1,e2,e3; x_Q) on the 56 monomials of total degree
     <= 5 from exact evaluations of the quadratic Sylvester resultant
     Res_X(S_3(x1,x2,X), S_3(x3,x_Q,X)).  It checks that the degree-5 part
     vanishes, that the e3^4 coefficient equals 1, and compares with fresh
     direct resultant evaluations.
  4. Homogenizes each quartic to G_i(e1,e2,e3,h) and computes the reduced
     grevlex (e1 > e2 > e3 > h) Groebner basis by Buchberger's algorithm with
     the product criterion.
  5. Independently checks monicity, reducedness, that every input G_i reduces
     to 0 modulo the basis, and that every non-product-criterion S-pair of the
     final basis reduces to 0.
  6. Computes the exact Hilbert numerator of the initial monomial ideal by
     inclusion-exclusion over lcm subsets, and records basis size, degree
     multiset, leading monomials and numerator for all 63 triples.
  7. Tests whether the non-generic-size exception x(Q) set is a union of
     complete order-3 automorphism orbits under x -> 107*x mod 127, and whether
     the arithmetic triples are phi-equivariant.

Prints ECDLP_RESULT_JSON as the final stdout line; exits 0 iff all checks pass.
"""
import heapq
import json
import math
import os
import sys
import time

P, A, B, R = 127, 0, 3, 127
MULT = 107

MONS = [(i, j, d - i - j) for d in range(6)
        for i in range(d + 1) for j in range(d - i + 1)]
assert len(MONS) == 56
MON_INDEX = {m: idx for idx, m in enumerate(MONS)}

# grevlex key for e1 > e2 > e3 > h (larger key = larger monomial), degree <= 32
KEY = {}
for _d in range(33):
    for _i in range(_d + 1):
        for _j in range(_d - _i + 1):
            for _k in range(_d - _i - _j + 1):
                _l = _d - _i - _j - _k
                KEY[(_i, _j, _k, _l)] = ((_d << 18) | ((31 - _l) << 12) |
                                         ((31 - _k) << 6) | (31 - _j))
KGET = KEY.__getitem__


class LCG:
    """Tiny deterministic linear congruential generator (no stdlib RNG)."""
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


def certify_curve(p, a, b, r):
    errs = []
    if not is_prime(p):
        errs.append("p not prime")
    if not is_prime(r):
        errs.append("r not prime")
    if (4 * a ** 3 + 27 * b ** 2) % p == 0:
        errs.append("singular curve")
    cnt = p + 1 + sum(legendre(x ** 3 + a * x + b, p) for x in range(p))
    if cnt != r:
        errs.append(f"point count {cnt} != r={r}")
    if abs(r - (p + 1)) > 2 * math.isqrt(p) + 1:
        errs.append("Hasse bound violation")
    return errs


# ---------- affine elliptic-curve arithmetic ----------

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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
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
    """Return list of (x, smaller_y) for every affine on-curve x."""
    pts = []
    for x in range(p):
        v = (x * x * x + a * x + b) % p
        if v == 0:
            continue  # no order-2 point on this odd-prime-order curve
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
            raise RuntimeError("sqrt failed")
        y_small = min(y, p - y)
        pts.append((x, y_small))
    return pts


# ---------- S_3 and quadratic resultant ----------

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


def solve_linear(rows, rhs, p):
    n = len(rhs)
    M = [rows[i][:] + [rhs[i] % p] for i in range(n)]
    for c in range(n):
        piv = c
        while piv < n and M[piv][c] % p == 0:
            piv += 1
        if piv == n:
            raise RuntimeError("singular interpolation matrix")
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
        inv_p = pow(M[c][c], -1, p)
        Mc = [(v * inv_p) % p for v in M[c]]
        M[c] = Mc
        for r in range(n):
            if r != c and M[r][c]:
                f = M[r][c]
                Mr = M[r]
                M[r] = [(Mr[j] - f * Mc[j]) % p for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


def monomial_row(e1, e2, e3, p):
    p1 = [1] * 6
    p2 = [1] * 6
    p3 = [1] * 6
    for t in range(1, 6):
        p1[t] = p1[t - 1] * e1 % p
        p2[t] = p2[t - 1] * e2 % p
        p3[t] = p3[t - 1] * e3 % p
    return [p1[i] * p2[j] % p * p3[k] % p for i, j, k in MONS]


def interpolate_s4(p, a, b, xq):
    rng = LCG(1089000 + 1000 * p + xq)
    rows = []
    vals = []
    basis = {}
    while len(rows) < 56:
        x1 = rng.rand(p)
        x2 = rng.rand(p)
        x3 = rng.rand(p)
        if x1 == x2 or x3 == xq:
            continue
        e1 = (x1 + x2 + x3) % p
        e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
        e3 = x1 * x2 * x3 % p
        row = monomial_row(e1, e2, e3, p)
        r = row[:]
        for c in sorted(basis):
            f = r[c]
            if f:
                bc = basis[c]
                r = [(u - f * v) % p for u, v in zip(r, bc)]
        piv = next((c for c in range(56) if r[c]), None)
        if piv is None:
            continue
        invp = pow(r[piv], -1, p)
        basis[piv] = [(v * invp) % p for v in r]
        rows.append(row)
        vals.append(resultant_s4(x1, x2, x3, xq, a, b, p))
    return solve_linear(rows, vals, p)


def eval_tilde(coeffs, e1, e2, e3, p):
    total = 0
    p1 = [1] * 6
    p2 = [1] * 6
    p3 = [1] * 6
    for t in range(1, 6):
        p1[t] = p1[t - 1] * e1 % p
        p2[t] = p2[t - 1] * e2 % p
        p3[t] = p3[t - 1] * e3 % p
    for c, (i, j, k) in zip(coeffs, MONS):
        total += c * p1[i] * p2[j] * p3[k]
    return total % p


# ---------- polynomials in (e1,e2,e3,h), grevlex e1>e2>e3>h ----------

def add_scaled(dst, src, factor, shift, p):
    si, sj, sk, sl = shift
    for e, c in src.items():
        key = (e[0] + si, e[1] + sj, e[2] + sk, e[3] + sl)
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


def divides(a, b):
    return (a[0] <= b[0] and a[1] <= b[1] and
            a[2] <= b[2] and a[3] <= b[3])


def make_monic(poly, p):
    exp = max(poly, key=KGET)
    lc = poly[exp]
    if lc == 1:
        return poly
    invlc = pow(lc, -1, p)
    return {e: (c * invlc) % p for e, c in poly.items()}


def reduce_poly(poly, basis, p):
    work = dict(poly)
    heap = [(-KEY[e], e) for e in work]
    heapq.heapify(heap)
    rem = {}
    heappop = heapq.heappop
    heappush = heapq.heappush
    while heap:
        _, exp = heappop(heap)
        coeff = work.get(exp)
        if coeff is None:
            continue
        chosen = None
        for lt, b in basis:
            if (lt[0] <= exp[0] and lt[1] <= exp[1] and
                    lt[2] <= exp[2] and lt[3] <= exp[3]):
                chosen = (lt, b)
                break
        if chosen is None:
            rem[exp] = coeff
            del work[exp]
            continue
        lt, b = chosen
        s0 = exp[0] - lt[0]
        s1 = exp[1] - lt[1]
        s2 = exp[2] - lt[2]
        s3 = exp[3] - lt[3]
        factor = (-coeff) % p
        for e, c in b.items():
            key = (e[0] + s0, e[1] + s1, e[2] + s2, e[3] + s3)
            add = (factor * c) % p
            old = work.get(key)
            if old is None:
                if add:
                    work[key] = add
                    heappush(heap, (-KEY[key], key))
            else:
                v = (old + add) % p
                if v:
                    work[key] = v
                else:
                    del work[key]
    return rem


def spolynomial(fi, gi, p):
    lf, f = fi
    lg, g = gi
    lcm = (max(lf[0], lg[0]), max(lf[1], lg[1]),
           max(lf[2], lg[2]), max(lf[3], lg[3]))
    sf = (lcm[0] - lf[0], lcm[1] - lf[1],
          lcm[2] - lf[2], lcm[3] - lf[3])
    sg = (lcm[0] - lg[0], lcm[1] - lg[1],
          lcm[2] - lg[2], lcm[3] - lg[3])
    out = {}
    add_scaled(out, f, 1, sf, p)
    add_scaled(out, g, p - 1, sg, p)
    return out, lcm


def is_coprime_pair(a, b):
    return (min(a[0], b[0]) == 0 and min(a[1], b[1]) == 0 and
            min(a[2], b[2]) == 0 and min(a[3], b[3]) == 0)


def groebner_reduced(G, p):
    basis = []
    for g in G:
        if not g:
            continue
        g = make_monic(dict(g), p)
        lt = max(g, key=KGET)
        basis.append((lt, g))
    pairs = [(i, j) for i in range(len(basis)) for j in range(i)]
    while pairs:
        best = 0
        bestd = None
        for idx, (i, j) in enumerate(pairs):
            lf = basis[i][0]
            lg = basis[j][0]
            d = (max(lf[0], lg[0]) + max(lf[1], lg[1]) +
                 max(lf[2], lg[2]) + max(lf[3], lg[3]))
            if bestd is None or d < bestd:
                bestd = d
                best = idx
        i, j = pairs.pop(best)
        lf = basis[i][0]
        lg = basis[j][0]
        if is_coprime_pair(lf, lg):
            continue
        sp, _ = spolynomial(basis[i], basis[j], p)
        r = reduce_poly(sp, basis, p)
        if r:
            r = make_monic(r, p)
            lt = max(r, key=KGET)
            new = len(basis)
            basis.append((lt, r))
            for k in range(new):
                pairs.append((k, new))
    # interreduction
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
    for i, (lt, b) in enumerate(basis):
        others = [x for j, x in enumerate(basis) if j != i]
        r = make_monic(reduce_poly(b, others, p), p)
        out.append(r)
    out.sort(key=lambda poly: KEY[max(poly, key=KGET)], reverse=True)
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
        d = m[0] + m[1] + m[2] + m[3]
        numer[d] = numer.get(d, 0) + c
    return {d: c for d, c in sorted(numer.items()) if c}


def verify_basis(B, G, p):
    errs = []
    lts = [max(poly, key=KGET) for poly in B]
    for i, poly in enumerate(B):
        lt = lts[i]
        if poly.get(lt) != 1:
            errs.append("basis element not monic")
        for exp in poly:
            for j, lt2 in enumerate(lts):
                if j != i and divides(lt2, exp):
                    errs.append("basis not reduced")
    info = [(lts[i], B[i]) for i in range(len(B))]
    for g in G:
        if reduce_poly(g, info, p):
            errs.append("input G_i does not reduce to 0")
    spair_total = 0
    spair_reduced = 0
    product_pairs = 0
    for i in range(len(B)):
        for j in range(i):
            spair_total += 1
            if is_coprime_pair(lts[i], lts[j]):
                product_pairs += 1
                continue
            sp, _ = spolynomial((lts[i], B[i]), (lts[j], B[j]), p)
            spair_reduced += 1
            if reduce_poly(sp, info, p):
                errs.append("S-pair does not reduce to 0")
    return errs, spair_total, spair_reduced, product_pairs, lts


GENERIC_DEGS = [4, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 10]
GENERIC_NUM = {0: 1, 4: -3, 8: 3, 12: -1}


def main():
    t0 = time.time()
    p, a, b, r = P, A, B, R
    violations = []
    violations.extend(certify_curve(p, a, b, r))

    pts = enumerate_points(p, a, b)
    if len(pts) != 63:
        violations.append(f"expected 63 on-curve x values, found {len(pts)}")
    on_curve_x = {x for x, y in pts}

    # exact arithmetic triples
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
        trip = (Q[0], Q2[0], Q3[0])
        if len(set(trip)) != 3:
            violations.append(f"Q={Q}: triple entries not distinct")
        if not all(xq in on_curve_x for xq in trip):
            violations.append(f"Q={Q}: triple entry off curve")
        triples.append((Q, trip))

    # interpolate tilde_S_4 for every needed x_Q
    coeffs = {}
    residual_checks = 0
    deg5_checks = 0
    e34_checks = 0
    for xq in sorted(on_curve_x):
        c = interpolate_s4(p, a, b, xq)
        coeffs[xq] = c
        deg5_checks += 1
        if any(v for v, (i, j, k) in zip(c, MONS) if i + j + k == 5):
            violations.append(f"xq={xq}: degree-5 part nonzero")
        e34_checks += 1
        if c[MON_INDEX[(0, 0, 4)]] % p != 1:
            violations.append(f"xq={xq}: e3^4 coefficient != 1")
        rng = LCG(77710890 + 1000 * p + xq)
        done = 0
        while done < 10:
            x1 = rng.rand(p)
            x2 = rng.rand(p)
            x3 = rng.rand(p)
            if x1 == x2 or x3 == xq:
                continue
            e1 = (x1 + x2 + x3) % p
            e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
            e3 = x1 * x2 * x3 % p
            residual_checks += 1
            done += 1
            if eval_tilde(c, e1, e2, e3, p) != resultant_s4(x1, x2, x3, xq, a, b, p):
                violations.append(f"xq={xq}: residual mismatch")

    # Groebner basis and Hilbert numerator for each of the 63 triples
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
                g[(i, j, k, 4 - d)] = co % p
            G.append(g)
        basis_red = groebner_reduced(G, p)
        errs, st, sr, pp, lts = verify_basis(basis_red, G, p)
        total_spair += st
        total_spair_red += sr
        total_product += pp
        violations.extend(f"Q={Q} triple={trip}: {e}" for e in errs)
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
        })

    # summary, exception set and automorphism-orbit check
    generic_num_count = sum(1 for s in systems if s['numerator_generic_CI'])
    size_counts = {}
    for s in systems:
        k = str(s['gb_size'])
        size_counts[k] = size_counts.get(k, 0) + 1
    exceptions = [s for s in systems if s['gb_size'] != 17]
    exception_xQ = sorted({s['Q'][0] for s in exceptions})
    exception_triples = [s['triple'] for s in exceptions]

    # order-3 automorphism (x,y)->(107x,y)
    mult = MULT
    if (mult * mult + mult + 1) % p != 0:
        violations.append("107^2+107+1 != 0 mod 127")
    if pow(mult, 3, p) != 1:
        violations.append("107^3 != 1 mod 127")
    # curve invariance
    for x, y in pts:
        nx = mult * x % p
        if (y * y - (nx ** 3 + a * nx + b)) % p != 0:
            violations.append(f"automorphism does not preserve curve at x={x}")
    orbit = []
    cur = 1
    for _ in range(3):
        orbit.append(cur)
        cur = mult * cur % p
    orbit_closed = cur == 1 and len(set(orbit)) == 3
    # canonical points with x in orbit keep the same smaller y
    y_by_x = {x: y for x, y in pts}
    orbit_y = [y_by_x.get(x) for x in orbit]
    orbit_points_match = (None not in orbit_y and len(set(orbit_y)) == 1)
    # triples transform equivariantly: T(mult*x mod p) = mult*T(x) mod p
    trip_by_x = {s['Q'][0]: s['triple'] for s in systems}
    equivariant = True
    equivariance_checks = 0
    for x in sorted(on_curve_x):
        src = trip_by_x[x]
        dst_expected = [(mult * v) % p for v in src]
        dst_actual = trip_by_x[(mult * x) % p]
        equivariance_checks += 1
        if dst_expected != dst_actual:
            equivariant = False
    # exception set as union of complete order-3 orbits
    exception_set = set(exception_xQ)
    orbit_closure_ok = all((mult * x) % p in exception_set for x in exception_set)
    orbit_sizes_ok = all(len({x, (mult * x) % p, (mult * mult * x) % p}) == 3
                         for x in exception_set)
    exception_is_union_of_orbits = orbit_closure_ok and orbit_sizes_ok
    # count distinct orbits represented in exception set
    exception_orbits = []
    seen = set()
    for x in exception_xQ:
        if x in seen:
            continue
        orb = sorted({x, (mult * x) % p, (mult * mult * x) % p})
        seen.update(orb)
        exception_orbits.append(orb)
    if not equivariant:
        violations.append("arithmetic triples not phi-equivariant")
    if not exception_is_union_of_orbits:
        violations.append("exception x(Q) set is not a union of order-3 orbits")

    # group systems by exact leading-monomial set (initial ideal)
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

    runtime = round(time.time() - t0, 2)
    summary = {
        'ok': not violations,
        'p': p, 'a': a, 'b': b, 'r': r,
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
        'orbit_xQ': sorted(orbit),
        'orbit_points_same_smaller_y': orbit_points_match,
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

    # deterministic stored-results comparison when the results file is present
    res_path = 'results_t10923.json'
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
        'systems': len(systems),
        'generic_numerator_count': generic_num_count,
        'generic_size_17_count': size_counts.get('17', 0),
        'exception_count': len(exceptions),
        'exception_xQ': exception_xQ,
        'exception_orbits': exception_orbits,
        'exception_is_union_of_orbits': exception_is_union_of_orbits,
        'triple_equivariant': equivariant,
        'residual_checks': residual_checks,
        'spair_nonproduct_reduced': total_spair_red,
        'distinct_leading_monomial_sets': len(lm_groups),
        'leading_monomial_set_counts': lm_group_sizes,
        'leading_monomial_variant_xQ': lm_variant_xQ,
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(compact, sort_keys=True))
    if violations:
        print('VIOLATIONS: ' + json.dumps(violations[:20]))
    return 0 if not violations else 1


if __name__ == '__main__':
    sys.exit(main())

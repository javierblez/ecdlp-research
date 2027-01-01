#!/usr/bin/env python3
"""T-10628: exceptional x_Q triples for symmetrized S_4 systems on the six
T-10420 prime-order curves (p = 101, 103, 107, 109, 113, 127).

Pure standard-library, deterministic.  For every triple in the deterministic
plan (116 triples across the six curves: baseline distinct, arithmetic-related
x(Q),x(2Q),x(3Q), translate, Q1+Q2, off-curve, random distinct, repeated-all,
and repeated-pair triples, plus the three members of the exceptional p=103
j=0 automorphism orbit) the script:

  1. Re-certifies each curve (p, r prime; nonsingular; exact group order r;
     Hasse bound).
  2. Reconstructs tilde_S_4(e1,e2,e3;x_Q) by exact interpolation from the
     Sylvester resultant Res_X(S_3(x1,x2,X), S_3(x3,x_Q,X)) on the 56
     monomials of total degree <= 5, checks the degree-5 part vanishes, that
     the e3^4 coefficient is 1, and compares with 8 fresh deterministic
     resultant evaluations per x_Q.
  3. Homogenizes G_i(e1,e2,e3,h) = h^4 * tilde_S_4(e1/h,e2/h,e3/h; x_Qi),
     computes the reduced grevlex (e1>e2>e3>h) Groebner basis by Buchberger
     with the product criterion.
  4. Independently checks monicity, reducedness, that every input G_i reduces
     to 0 modulo the basis, and that every non-product-criterion S-pair of the
     final basis reduces to 0 (Buchberger criterion).
  5. Computes the exact Hilbert numerator of the initial monomial ideal by
     inclusion-exclusion (dynamic programming over lcm subsets), and records
     basis size, degree multiset, leading monomials and numerator.
  6. Compares every computed record with results_t10628.json when present.
Prints ECDLP_RESULT_JSON as the final stdout line; exits 0 iff all checks pass.
"""
import json
import math
import os
import random
import sys
import time

CURVES = [
    (101, 6, 9, 83),
    (103, 0, 5, 97),
    (107, 1, 4, 107),
    (109, 0, 11, 127),
    (113, 1, 9, 113),
    (127, 0, 3, 127),
]
BASELINE = {
    101: [(79, 87, 41), (55, 32, 4), (47, 59, 9)],
    103: [(67, 52, 11), (9, 6, 76), (87, 23, 70)],
    107: [(81, 80, 87), (94, 89, 95), (57, 55, 43)],
    109: [(70, 8, 94), (35, 33, 37), (19, 68, 26)],
    113: [(58, 98, 64), (65, 16, 70), (51, 66, 108)],
    127: [(21, 45, 43), (99, 70, 15), (16, 77, 40)],
}
MONS = [(i, j, d - i - j) for d in range(6)
        for i in range(d + 1) for j in range(d - i + 1)]
assert len(MONS) == 56

# grevlex e1 > e2 > e3 > h key table for all exponents of total degree <= 24
KEY = {}
for i in range(25):
    for j in range(25 - i):
        for k in range(25 - i - j):
            for l in range(25 - i - j - k):
                d = i + j + k + l
                KEY[(i, j, k, l)] = ((d << 20) | ((24 - l) << 14) |
                                     ((24 - k) << 7) | (24 - j))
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


def certify_curve(p, a, b, r, sq):
    errs = []
    if not is_prime(p):
        errs.append("p not prime")
    if not is_prime(r):
        errs.append("r not prime")
    if (4 * a ** 3 + 27 * b ** 2) % p == 0:
        errs.append("singular")
    cnt = p + 1 + sum(legendre(x ** 3 + a * x + b, p) for x in range(p))
    if cnt != r:
        errs.append(f"point count {cnt} != r={r}")
    if abs(r - (p + 1)) > 2 * math.isqrt(p) + 1:
        errs.append("Hasse violation")
    return errs


# ---------- elliptic curve arithmetic ----------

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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k, P, a, p):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, a, p)
        P = ec_add(P, P, a, p)
        k >>= 1
    return R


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


# ---------- S_3, resultant, interpolation ----------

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
        while not M[piv][c] % p:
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
    rng = random.Random(1062800 + 1000 * p + xq)
    rows, vals, basis = [], [], {}
    while len(rows) < 56:
        x1, x2, x3 = (rng.randrange(p) for _ in range(3))
        if x1 == x2 or x3 == xq:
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
    return solve_linear(rows, vals, p)


def eval_tilde(coeffs, e1, e2, e3, p):
    return sum(c * pow(e1, i, p) * pow(e2, j, p) % p * pow(e3, k, p)
               for c, (i, j, k) in zip(coeffs, MONS)) % p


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
    return a[0] <= b[0] and a[1] <= b[1] and a[2] <= b[2] and a[3] <= b[3]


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
    lcm = (max(lf[0], lg[0]), max(lf[1], lg[1]),
           max(lf[2], lg[2]), max(lf[3], lg[3]))
    sf = (lcm[0] - lf[0], lcm[1] - lf[1], lcm[2] - lf[2], lcm[3] - lf[3])
    sg = (lcm[0] - lg[0], lcm[1] - lg[1], lcm[2] - lg[2], lcm[3] - lg[3])
    out = {}
    add_scaled(out, f, lcinvf, sf, p)
    add_scaled(out, g, (-lcinvg) % p, sg, p)
    return out, lcm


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
            d = (max(lf[0], lg[0]) + max(lf[1], lg[1]) +
                 max(lf[2], lg[2]) + max(lf[3], lg[3]))
            if bestd is None or d < bestd:
                bestd = d
                best = idx
        i, j = pairs.pop(best)
        lf = basis[i][0]
        lg = basis[j][0]
        if (min(lf[0], lg[0]) == 0 and min(lf[1], lg[1]) == 0 and
                min(lf[2], lg[2]) == 0 and min(lf[3], lg[3]) == 0):
            continue
        sp, _ = spoly_info(basis[i], basis[j], p)
        r = reduce_poly(sp, basis, p)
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
        r = make_monic(reduce_poly(b, others, p), p, inv)
        out.append(r)
    out.sort(key=lambda b: KEY[max(b, key=KGET)], reverse=True)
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


# ---------- deterministic triple plan ----------

def build_plan(p, a, b, r, pts, off):
    base = [(tuple(t), 'baseline_distinct') for t in BASELINE[p]]
    xs = [x for x, y in pts]
    q0, q1, q2 = xs[0], xs[1], xs[2]
    o0, o1, o2 = off[0], off[1], off[2]
    plan = list(base)
    seen = {tuple(sorted(t)) for t, _ in base}

    def add(kind, t):
        t = tuple(int(v) % p for v in t)
        key = tuple(sorted(t))
        if key in seen:
            return False
        seen.add(key)
        plan.append((t, kind))
        return True

    # arithmetic-related triple x(Q), x(2Q), x(3Q)
    for Q in pts:
        R2 = ec_mul(2, Q, a, p)
        R3 = ec_mul(3, Q, a, p)
        if R2 is not None and R3 is not None:
            t = (Q[0], R2[0], R3[0])
            if len(set(t)) == 3 and add('related_arithmetic', t):
                break
    # collinear/sum triple x(Q1), x(Q2), x(Q1+Q2)
    found = False
    for i in range(len(pts)):
        for j in range(i + 1, len(pts)):
            S = ec_add(pts[i], pts[j], a, p)
            if S is None:
                continue
            t = (pts[i][0], pts[j][0], S[0])
            if len(set(t)) == 3 and add('related_sum', t):
                found = True
                break
        if found:
            break
    # translate triple x(Q), x(Q+P), x(Q-P)
    found = False
    for i in range(len(pts)):
        for j in range(len(pts)):
            if i == j:
                continue
            Qp = ec_add(pts[i], pts[j], a, p)
            Qm = ec_add(pts[i], ec_neg(pts[j], p), a, p)
            if Qp is None or Qm is None:
                continue
            t = (pts[i][0], Qp[0], Qm[0])
            if len(set(t)) == 3 and add('related_translate', t):
                found = True
                break
        if found:
            break
    add('offcurve_mixed', (o0, q0, q1))
    add('offcurve_all', (o0, o1, o2))
    add('offcurve_mixed2', (o0, o1, q0))
    # repeated-all and repeated-pair triples
    add('repeated_all', (q0, q0, q0))
    add('repeated_all', (q1, q1, q1))
    add('repeated_all', (q2, q2, q2))
    for t in [(q0, q0, q1), (q1, q1, q0),
              (q2, q2, q0), (q0, q0, q2),
              (q0, q0, o0), (o0, o0, q0), (q2, q2, o0)]:
        add('repeated_two', t)
    if p == 103:
        add('related_arithmetic_orbit', (9, 42, 60))
        add('related_arithmetic_orbit', (92, 86, 64))
    return plan


def verify_system(B, G, lts, p):
    """Independent checks on a reduced GB certificate."""
    errs = []
    # monic and reduced
    for i, poly in enumerate(B):
        lt = lts[i]
        if poly.get(lt) != 1:
            errs.append("not monic")
        for exp in poly:
            for j, lt2 in enumerate(lts):
                if j != i and divides(lt2, exp):
                    errs.append("not reduced")
    basis_info = [(lts[i], 1, B[i]) for i in range(len(B))]
    # inputs reduce to 0
    for g in G:
        if reduce_poly(g, basis_info, p):
            errs.append("G_i does not reduce to 0")
    # S-pairs (product criterion pairs are skipped by Buchberger's theorem)
    spair_total = 0
    spair_reduced = 0
    product_pairs = 0
    for i in range(len(B)):
        for j in range(i):
            spair_total += 1
            lf = lts[i]
            lg = lts[j]
            if (min(lf[0], lg[0]) == 0 and min(lf[1], lg[1]) == 0 and
                    min(lf[2], lg[2]) == 0 and min(lf[3], lg[3]) == 0):
                product_pairs += 1
                continue
            fi = (lf, 1, B[i])
            gj = (lg, 1, B[j])
            sp, _ = spoly_info(fi, gj, p)
            spair_reduced += 1
            if reduce_poly(sp, basis_info, p):
                errs.append("S-pair does not reduce to 0")
    return errs, spair_total, spair_reduced, product_pairs


def main():
    t0 = time.time()
    violations = []
    residual_checks = 0
    total_spair_checks = 0
    total_spair_reduced = 0
    total_product_pairs = 0
    curves_out = []
    systems_out = []
    for (p, a, b, r) in CURVES:
        inv = [0] * p
        for x in range(1, p):
            inv[x] = pow(x, -1, p)
        pts, sq = curve_points(p, a, b)
        errs = certify_curve(p, a, b, r, sq)
        violations.extend(f"p={p}: {e}" for e in errs)
        off = [x for x in range(p)
               if (x * x * x + a * x + b) % p not in sq]
        plan = build_plan(p, a, b, r, pts, off)
        curves_out.append({
            'p': p, 'a': a, 'b': b, 'r': r,
            'point_count': p + 1 + sum(legendre(x ** 3 + a * x + b, p)
                                       for x in range(p)),
            'on_curve_x_count': len(pts), 'off_curve_x_count': len(off),
            'triples': len(plan),
        })
        # interpolate each needed x_Q once and check residuals
        coeffs = {}
        for trip, kind in plan:
            for xq in trip:
                if xq in coeffs:
                    continue
                c = interpolate_s4(p, a, b, xq)
                coeffs[xq] = c
                if any(v for v, (i, j, k) in zip(c, MONS)
                       if i + j + k == 5):
                    violations.append(f"p={p} xq={xq}: degree-5 part nonzero")
                if c[MONS.index((0, 0, 4))] != 1:
                    violations.append(f"p={p} xq={xq}: e3^4 coeff != 1")
                rng = random.Random(77710628 + 1000 * p + xq)
                done = 0
                while done < 8:
                    x1, x2, x3 = (rng.randrange(p) for _ in range(3))
                    if x1 == x2 or x3 == xq:
                        continue
                    e1 = (x1 + x2 + x3) % p
                    e2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
                    e3 = x1 * x2 * x3 % p
                    residual_checks += 1
                    done += 1
                    if eval_tilde(c, e1, e2, e3, p) != \
                            resultant_s4(x1, x2, x3, xq, a, b, p):
                        violations.append(f"p={p} xq={xq}: residual mismatch")
        for trip, kind in plan:
            G = []
            for xq in trip:
                g = {}
                for co, (i, j, k) in zip(coeffs[xq], MONS):
                    if co and i + j + k <= 4:
                        g[(i, j, k, 4 - i - j - k)] = co
                G.append(g)
            B = groebner_plain(G, p, inv)
            lts = [max(poly, key=KGET) for poly in B]
            errs, st, sr, pp = verify_system(B, G, lts, p)
            total_spair_checks += st
            total_spair_reduced += sr
            total_product_pairs += pp
            violations.extend(f"p={p} trip={trip}: {e}" for e in errs)
            numer = hilbert_numerator(lts)
            semantics = {
                '0': 1, '4': -3, '8': 3, '12': -1,
            }
            generic_num = numer == {0: 1, 4: -3, 8: 3, 12: -1}
            generic_shape = (sorted(sum(t) for t in lts) ==
                             [4, 4, 4, 5, 5, 6, 6, 7, 7, 7, 7, 8, 8, 8, 9, 9, 10])
            on_flags = []
            for xq in trip:
                val = (xq * xq * xq + a * xq + b) % p
                on_flags.append(val != 0 and legendre(val, p) == 1)
            systems_out.append({
                'p': p, 'a': a, 'b': b, 'r': r,
                'triple': list(trip), 'family': kind,
                'distinct_xQ': len(set(trip)),
                'xQ_on_curve': on_flags,
                'gb_size': len(B),
                'gb_degrees': sorted(sum(t) for t in lts),
                'leading_monomials': [list(t) for t in lts],
                'gb_terms': [len(poly) for poly in B],
                'hilbert_numerator': {str(d): c for d, c in numer.items()},
                'numerator_generic_CI': generic_num,
                'basis_shape_generic_17': generic_shape,
            })
    # summary counts
    generic_num = [s for s in systems_out if s['numerator_generic_CI']]
    exceptions = [s for s in systems_out
                  if not s['numerator_generic_CI'] and
                  not (s['distinct_xQ'] == 1 and
                       s['hilbert_numerator'] == {'0': 1, '4': -1})]
    shape_outliers = [s for s in systems_out
                      if s['numerator_generic_CI'] and
                      not s['basis_shape_generic_17']]
    by_family = {}
    for s in systems_out:
        by_family[s['family']] = by_family.get(s['family'], 0) + 1
    num_counts = {}
    for s in systems_out:
        k = json.dumps(s['hilbert_numerator'], sort_keys=True)
        num_counts[k] = num_counts.get(k, 0) + 1
    summary = {
        'ok': not violations,
        'curves': len(curves_out),
        'systems': len(systems_out),
        'residual_checks': residual_checks,
        'spair_total': total_spair_checks,
        'spair_nonproduct_reduced': total_spair_reduced,
        'product_criterion_pairs': total_product_pairs,
        'generic_numerator_count': len(generic_num),
        'repeated_all_count': by_family.get('repeated_all', 0),
        'repeated_two_count': by_family.get('repeated_two', 0),
        'basis_shape_outliers_generic_numerator': len(shape_outliers),
        'families': by_family,
        'numerator_counts': num_counts,
        'violations': violations[:20],
        'runtime_s': round(time.time() - t0, 2),
    }
    out = {'summary': summary, 'curves': curves_out, 'systems': systems_out}
    # compare with stored results if present
    if os.path.exists('results_t10628.json'):
        try:
            stored = json.load(open('results_t10628.json'))
            if stored.get('systems') != systems_out:
                violations.append('stored results systems mismatch')
            if stored.get('curves') != curves_out:
                violations.append('stored results curves mismatch')
        except Exception as exc:
            violations.append(f'stored results unreadable: {exc}')
    if violations:
        summary['ok'] = False
        summary['violations'] = violations[:20]
    if not os.path.exists('results_t10628.json'):
        with open('results_t10628.json', 'w') as f:
            json.dump(out, f, indent=1)
    print(json.dumps(out))
    compact = {
        'ok': summary['ok'],
        'systems': len(systems_out),
        'generic_numerator_count': len(generic_num),
        'repeated_all_count': by_family.get('repeated_all', 0),
        'repeated_two_count': by_family.get('repeated_two', 0),
        'basis_shape_outliers_generic_numerator': len(shape_outliers),
        'residual_checks': residual_checks,
        'spair_nonproduct_reduced': total_spair_reduced,
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(compact))
    return 0 if summary['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())

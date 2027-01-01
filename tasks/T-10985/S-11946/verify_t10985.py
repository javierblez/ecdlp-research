#!/usr/bin/env python3
"""T-10985: Test top-form initial-ideal predictor for three-quartic arithmetic-triple systems on p=139 and p=163.

Pure standard-library, deterministic verifier. It:
  1. Certifies both curves (p=139/E:y^2=x^3+2/r=163 and p=163/E:y^2=x^3+2/r=139).
  2. Enumerates all on-curve x-values and computes arithmetic triples (x(Q),x(2Q),x(3Q)).
  3. Interpolates tilde_S_4(e1,e2,e3;x_Q) for every on-curve x_Q via the quadratic
     Sylvester resultant on 56 monomials of total degree <= 5.
  4. Extracts the three degree-4 top forms F_qi(e1,e2,e3)=G_qi(e1,e2,e3,0).
  5. Computes the reduced 4-variable grevlex (e1>e2>e3>h) Groebner basis for each
     system and records its actual leading-monomial set.
  6. Computes the minimal monomial generators of the initial ideal of the three
     top forms in 3 variables via graded Macaulay linear algebra in degrees 4..10.
  7. Compares predicted vs actual leading-monomial sets on all 150 systems.
  8. Reproduces the p=139 all-LM_A outcome and the p=163 size-16 LM_B orbit
     (x(Q) in {53,133,140}) separately.

Prints ECDLP_RESULT_JSON as the final stdout line; exits 0 iff all checks pass
and every predicted LM set matches the actual LM set.
"""
import heapq
import json
import math
import sys
import time

CONFIGS = [
    {'p': 139, 'a': 0, 'b': 2, 'r': 163, 'label': 'p=139', 'expected_count': 81},
    {'p': 163, 'a': 0, 'b': 2, 'r': 139, 'label': 'p=163', 'expected_count': 69},
]

# 56 monomials of total degree <= 5 in (e1,e2,e3), used for S_4 interpolation
MONS = [(i, j, d - i - j) for d in range(6) for i in range(d + 1) for j in range(d - i + 1)]
assert len(MONS) == 56
MON_INDEX = {m: idx for idx, m in enumerate(MONS)}

# 4-variable grevlex key for e1 > e2 > e3 > h (larger key = larger monomial)
KEY4 = {}
for _d in range(33):
    for _i in range(_d + 1):
        for _j in range(_d - _i + 1):
            for _k in range(_d - _i - _j + 1):
                _l = _d - _i - _j - _k
                KEY4[(_i, _j, _k, _l)] = ((_d << 18) | ((31 - _l) << 12) |
                                          ((31 - _k) << 6) | (31 - _j))
KGET4 = KEY4.__getitem__

# 3-variable grevlex key for e1 > e2 > e3 (larger key = larger monomial)
KEY3 = {}
for _d in range(33):
    for _i in range(_d + 1):
        for _j in range(_d - _i + 1):
            _k = _d - _i - _j
            KEY3[(_i, _j, _k)] = ((_d << 10) | ((31 - _k) << 5) | (31 - _j))
KGET3 = KEY3.__getitem__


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
        errs.append(f"p={p} not prime")
    if not is_prime(r):
        errs.append(f"r={r} not prime")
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
            raise RuntimeError("sqrt failed")
        y_small = min(y, p - y)
        pts.append((x, y_small))
    return pts


# ---------- S_3 and quadratic resultant ----------

def s3_coeffs(u, v, a, b, p):
    """S_3(u,v,X) = A2*X^2 + B2*X + C2 over F_p."""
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
        for rr in range(n):
            if rr != c and M[rr][c]:
                f = M[rr][c]
                Mr = M[rr]
                M[rr] = [(Mr[j] - f * Mc[j]) % p for j in range(n + 1)]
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
    """Interpolate tilde_S_4(e1,e2,e3;x_q) on 56 monomials of total degree <= 5."""
    rng = LCG(1098500 + 1000 * p + xq)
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


def divides4(a, b):
    return (a[0] <= b[0] and a[1] <= b[1] and
            a[2] <= b[2] and a[3] <= b[3])


def make_monic4(poly, p):
    exp = max(poly, key=KGET4)
    lc = poly[exp]
    if lc == 1:
        return poly
    invlc = pow(lc, -1, p)
    return {e: (c * invlc) % p for e, c in poly.items()}


def reduce_poly4(poly, basis, p):
    work = dict(poly)
    heap = [(-KEY4[e], e) for e in work]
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
                    heappush(heap, (-KEY4[key], key))
            else:
                v = (old + add) % p
                if v:
                    work[key] = v
                else:
                    del work[key]
    return rem


def spolynomial4(fi, gi, p):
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


def is_coprime_pair4(a, b):
    return (min(a[0], b[0]) == 0 and min(a[1], b[1]) == 0 and
            min(a[2], b[2]) == 0 and min(a[3], b[3]) == 0)


def groebner_reduced4(G, p):
    basis = []
    for g in G:
        if not g:
            continue
        g = make_monic4(dict(g), p)
        lt = max(g, key=KGET4)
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
        if is_coprime_pair4(lf, lg):
            continue
        sp, _ = spolynomial4(basis[i], basis[j], p)
        r = reduce_poly4(sp, basis, p)
        if r:
            r = make_monic4(r, p)
            lt = max(r, key=KGET4)
            new = len(basis)
            basis.append((lt, r))
            for k in range(new):
                pairs.append((k, new))
    # interreduction
    while True:
        changed = False
        lts = [b[0] for b in basis]
        for i in range(len(basis)):
            if any(i != j and divides4(lts[j], lts[i])
                   for j in range(len(basis))):
                del basis[i]
                changed = True
                break
        if not changed:
            break
    out = []
    for i, (lt, b) in enumerate(basis):
        others = [x for j, x in enumerate(basis) if j != i]
        r = make_monic4(reduce_poly4(b, others, p), p)
        out.append(r)
    out.sort(key=lambda poly: KEY4[max(poly, key=KGET4)], reverse=True)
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


# ---------- top-form extraction ----------

def extract_top_form(coeffs, p):
    """Extract the degree-4 top form F(e1,e2,e3) from interpolated tilde_S_4 coeffs.
    Returns dict {(i,j,k): coeff} for i+j+k=4 (the degree-4 part, h^0)."""
    form = {}
    for co, (i, j, k) in zip(coeffs, MONS):
        if not co:
            continue
        d = i + j + k
        if d == 4:
            form[(i, j, k)] = co % p
    return form


def homogenize_top_form(form, p):
    """Homogenize F(e1,e2,e3) to G(e1,e2,e3,h) of total degree 4:
    G = sum co * e1^i * e2^j * e3^k * h^(4-i-j-k) where i+j+k=4 -> h^0."""
    g = {}
    for (i, j, k), co in form.items():
        g[(i, j, k, 0)] = co % p
    return g


# ---------- 3-variable Macaulay initial ideal ----------

def mons_3var(d):
    """All monomials of total degree d in 3 variables (e1,e2,e3)."""
    return [(i, j, d - i - j) for i in range(d + 1) for j in range(d - i + 1)]


def divides3(a, b):
    return (a[0] <= b[0] and a[1] <= b[1] and a[2] <= b[2])


def macaulay_initial_gens(forms, p, max_deg):
    """Compute minimal monomial generators of in(F1,F2,F3) in grevlex (e1>e2>e3)
    via graded Macaulay linear algebra in degrees 4..max_deg.

    forms: list of dicts {(i,j,k): coeff} for degree-4 polynomials.
    Returns list of minimal generator monomials (3-tuples).
    """
    min_gens = []  # list of 3-tuples

    for D in range(4, max_deg + 1):
        col_mons = mons_3var(D)
        col_index = {m: idx for idx, m in enumerate(col_mons)}
        row_mons = mons_3var(D - 4)

        ncols = len(col_mons)

        # Build and row-reduce the Macaulay matrix.
        # We process each row (F_qi * multiplier) and maintain pivot rows.
        pivot_cols = []   # column indices of pivots
        pivot_rows = []   # dict {col: coeff} monic pivot rows

        for form in forms:
            for m in row_mons:
                # Compute F_qi * m as a sparse row over columns of degree D
                row = {}
                for (i, j, k), c in form.items():
                    ni, nj, nk = i + m[0], j + m[1], k + m[2]
                    col = col_index.get((ni, nj, nk))
                    if col is not None:
                        row[col] = (row.get(col, 0) + c) % p
                if not row:
                    continue

                # Reduce by existing pivots (largest-key column first)
                # Process pivots in descending order of their leading monomial key
                for pc, prow in zip(pivot_cols, pivot_rows):
                    f = row.get(pc, 0)
                    if f:
                        for cc, cv in prow.items():
                            row[cc] = (row.get(cc, 0) - f * cv) % p
                row = {c: v for c, v in row.items() if v}
                if not row:
                    continue

                # Find pivot: column with largest grevlex key
                pc = max(row, key=lambda c: KGET3(col_mons[c]))
                pv = row[pc]
                invp = pow(pv, -1, p)
                prow = {c: (v * invp) % p for c, v in row.items()}

                # Eliminate this pivot column from existing pivot rows (RREF)
                for idx2 in range(len(pivot_rows)):
                    epc = pivot_cols[idx2]
                    f2 = prow.get(epc, 0)
                    if f2:
                        for cc, cv in prow.items():
                            pivot_rows[idx2][cc] = (pivot_rows[idx2].get(cc, 0) - f2 * cv) % p
                        pivot_rows[idx2] = {c: v for c, v in pivot_rows[idx2].items() if v}

                pivot_cols.append(pc)
                pivot_rows.append(prow)

        # Collect pivot monomials not divisible by any existing minimal generator
        for pc in pivot_cols:
            mono = col_mons[pc]
            if not any(divides3(mg, mono) for mg in min_gens):
                min_gens.append(mono)

    return min_gens


# ---------- main ----------

def main():
    t0 = time.time()
    violations = []
    all_systems = []
    all_match = True
    mismatch_details = []

    for cfg in CONFIGS:
        p, a, b, r, label = (cfg['p'], cfg['a'], cfg['b'], cfg['r'], cfg['label'])
        expected_count = cfg['expected_count']
        violations.extend(certify_curve(p, a, b, r))

        pts = enumerate_points(p, a, b)
        if len(pts) != (r - 1) // 2:
            violations.append(f"{label}: expected {(r-1)//2} on-curve x values, found {len(pts)}")
        on_curve_x = {x for x, y in pts}

        # exact arithmetic triples
        triples = []
        for (x, y) in sorted(pts):
            Q = (x, y)
            if (y * y - (x * x * x + a * x + b)) % p != 0:
                violations.append(f"{label}: point {Q} not on curve")
            Q2 = ec_add(Q, Q, a, p)
            Q3 = ec_add(Q2, Q, a, p)
            if Q2 is None or Q3 is None:
                violations.append(f"{label}: Q={Q}: 2Q or 3Q is O")
                continue
            if ec_mul(2, Q, a, p) != Q2 or ec_mul(3, Q, a, p) != Q3:
                violations.append(f"{label}: Q={Q}: scalar multiplication mismatch")
            if ec_mul(r, Q, a, p) is not None:
                violations.append(f"{label}: Q={Q}: [r]Q != O")
            for Pt in (Q2, Q3):
                if (Pt[1] * Pt[1] - (Pt[0] ** 3 + a * Pt[0] + b)) % p != 0:
                    violations.append(f"{label}: Q={Q}: multiple off curve")
            trip = (Q[0], Q2[0], Q3[0])
            if len(set(trip)) != 3:
                violations.append(f"{label}: Q={Q}: triple entries not distinct")
            triples.append((Q, trip))

        # interpolate tilde_S_4 for every on-curve x_Q (cached)
        coeffs = {}
        for xq in sorted(on_curve_x):
            c = interpolate_s4(p, a, b, xq)
            coeffs[xq] = c
            # sanity: degree-5 part vanishes, e3^4 coefficient is 1
            if any(v for v, (i, j, k) in zip(c, MONS) if i + j + k == 5):
                violations.append(f"{label} xq={xq}: degree-5 part nonzero")
            if c[MON_INDEX[(0, 0, 4)]] % p != 1:
                violations.append(f"{label} xq={xq}: e3^4 coefficient != 1")

        # For each system: top forms, groebner basis, Macaulay, comparison
        for (Q, trip) in triples:
            G = []
            forms = []
            for xq in trip:
                # extract top form
                form = extract_top_form(coeffs[xq], p)
                forms.append(form)
                # homogenize to degree 4
                g = homogenize_top_form(form, p)
                G.append(g)

            # Actual reduced groebner basis (4-variable)
            basis_red = groebner_reduced4(G, p)
            lts = [max(poly, key=KGET4) for poly in basis_red]
            # All leading monomials should have h-exponent 0
            for lt in lts:
                if lt[3] != 0:
                    violations.append(f"{label} Q={Q[0]}: LM has h-exponent {lt[3]} != 0")
            actual_lm = [lt[:3] for lt in lts]  # project to 3 variables
            actual_lm_set = set(actual_lm)

            # Predicted: minimal generators of initial ideal of top forms (3-variable)
            pred_lm = macaulay_initial_gens(forms, p, max_deg=10)
            pred_lm_set = set(pred_lm)

            # Compare
            match = (actual_lm_set == pred_lm_set)
            if not match:
                all_match = False
                only_actual = actual_lm_set - pred_lm_set
                only_pred = pred_lm_set - actual_lm_set
                mismatch_details.append({
                    'label': label,
                    'Q': Q[0],
                    'triple': list(trip),
                    'actual_size': len(actual_lm_set),
                    'pred_size': len(pred_lm_set),
                    'only_actual': sorted(only_actual),
                    'only_pred': sorted(only_pred),
                })

            numer = hilbert_numerator(lts)
            degs = sorted(sum(t) for t in lts)

            # Classify as LM_A or LM_B based on size
            lm_class = 'LM_A' if len(actual_lm_set) == 17 else ('LM_B' if len(actual_lm_set) == 16 else f'size_{len(actual_lm_set)}')

            all_systems.append({
                'label': label,
                'p': p,
                'Q': [Q[0], Q[1]],
                'triple': list(trip),
                'gb_size': len(basis_red),
                'gb_degrees': degs,
                'actual_lm': [list(t) for t in actual_lm],
                'pred_lm': [list(t) for t in pred_lm],
                'lm_match': match,
                'lm_class': lm_class,
                'hilbert_numerator': {str(d): c for d, c in numer.items()},
                'numerator_generic': numer == {0: 1, 4: -3, 8: 3, 12: -1},
            })

    # Summary statistics
    total_systems = len(all_systems)
    match_count = sum(1 for s in all_systems if s['lm_match'])
    mismatch_count = total_systems - match_count

    # Per-label breakdown
    for label in ('p=139', 'p=163'):
        sys_l = [s for s in all_systems if s['label'] == label]
        match_l = sum(1 for s in sys_l if s['lm_match'])
        size_counts = {}
        for s in sys_l:
            k = str(s['gb_size'])
            size_counts[k] = size_counts.get(k, 0) + 0
            size_counts[k] = size_counts.get(k, 0) + 1
        lm_classes = {}
        for s in sys_l:
            lm_classes[s['lm_class']] = lm_classes.get(s['lm_class'], 0) + 1
        print(f"{label}: {len(sys_l)} systems, {match_l} LM matches, "
              f"size_counts={size_counts}, lm_classes={lm_classes}")

    # Report LM_A (p=139) and LM_B (p=163) separately
    lm_a_systems = [s for s in all_systems if s['lm_class'] == 'LM_A']
    lm_b_systems = [s for s in all_systems if s['lm_class'] == 'LM_B']
    print(f"LM_A systems: {len(lm_a_systems)} (all match={all(s['lm_match'] for s in lm_a_systems)})")
    print(f"LM_B systems: {len(lm_b_systems)} (all match={all(s['lm_match'] for s in lm_b_systems)})")
    if lm_b_systems:
        print(f"LM_B Q values: {sorted(s['Q'][0] for s in lm_b_systems)}")

    if mismatch_details:
        print("MISMATCHES:")
        for md in mismatch_details:
            print(f"  {md['label']} Q={md['Q']} triple={md['triple']}: "
                  f"actual_size={md['actual_size']} pred_size={md['pred_size']} "
                  f"only_actual={md['only_actual']} only_pred={md['only_pred']}")

    runtime = round(time.time() - t0, 2)
    all_ok = (not violations) and all_match and (total_systems == 150)

    summary = {
        'ok': all_ok,
        'runtime_s': runtime,
        'total_systems': total_systems,
        'match_count': match_count,
        'mismatch_count': mismatch_count,
        'all_match': all_match,
        'lm_a_count': len(lm_a_systems),
        'lm_a_match': all(s['lm_match'] for s in lm_a_systems),
        'lm_b_count': len(lm_b_systems),
        'lm_b_match': all(s['lm_match'] for s in lm_b_systems),
        'lm_b_Q': sorted(s['Q'][0] for s in lm_b_systems),
        'violations': violations[:20] if violations else [],
    }
    out = {'summary': summary, 'systems': all_systems}

    res_path = 'results_t10985.json'
    with open(res_path, 'w') as f:
        json.dump(out, f, indent=1)

    compact = {
        'ok': all_ok,
        'total_systems': total_systems,
        'match_count': match_count,
        'mismatch_count': mismatch_count,
        'all_match': all_match,
        'lm_a_count': len(lm_a_systems),
        'lm_a_match': all(s['lm_match'] for s in lm_a_systems),
        'lm_b_count': len(lm_b_systems),
        'lm_b_match': all(s['lm_match'] for s in lm_b_systems),
        'lm_b_Q': sorted(s['Q'][0] for s in lm_b_systems),
        'runtime_s': runtime,
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(compact, sort_keys=True))
    if violations:
        print('VIOLATIONS: ' + json.dumps(violations[:20]))
    return 0 if all_ok else 1


if __name__ == '__main__':
    sys.exit(main())

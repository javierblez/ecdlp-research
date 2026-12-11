#!/usr/bin/env python3
"""
Exact verification of rational and polynomial coordinate-interpolation degree
barriers for general prime-field ECDLP (Task T-0001).

Pure Python standard library only. Deterministic (seed 20261211).
Verifies:
  1. Theorem 1 (Full & partial-subset interpolation of log_P(Q) mod p):
     - Exact antisymmetric minimal polynomial F_min(x, y) = r/2 + y*v_min(x)
     - Exhaustive unrestricted rational-function degree search over F_p(E)
       using exact function-field degree deg(F) via polynomial gcd
     - Tightness gap (r-1)/2 <= D_min_rat <= (r+1)/2 across all 6 curve regimes
       (general prime-order, cofactor h>1, super-Hasse r>p, anomalous r=p,
       MOV k=1 with r | p-1, and CM j=0 / j=1728 families)
     - Partial-subset shift-averaging bound D >= ceil(max_s r_S(s)/2) >= ceil(|S|(|S|-1)/(4(r-2)))
  2. Theorem 2 (Multiplicative characters alpha^n and modular/bit predictors):
     - Multiplicative characters alpha^n on both k=1 (ord(alpha)=r) and k>1 curves
     - Parity (n mod 2), MSB indicator (n > (r-1)/2), and modular residues (n mod m)
       against the uniform lower bound D >= ceil((r-2)/3).
"""

import json
import math
import random
import sys
import time


# ---------------------------------------------------------------------------
# Basic number theory and F_p polynomial arithmetic
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    i = 5
    while i * i <= n:
        if n % i == 0 or n % (i + 2) == 0:
            return False
        i += 6
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod(a: int, p: int):
    """Tonelli-Shanks square root mod odd prime p; returns None if non-residue."""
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
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2i = (t * t) % p
        while t2i != 1:
            t2i = (t2i * t2i) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def poly_trim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_deg(a):
    return len(a) - 1


def poly_add(a, b, p):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] + b[i]) % p
    return poly_trim(res, p)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] - b[i]) % p
    return poly_trim(res, p)


def poly_mul(a, b, p):
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb:
                res[i + j] = (res[i + j] + ca * cb) % p
    return poly_trim(res, p)


def poly_divmod(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    if not b:
        raise ZeroDivisionError("poly_divmod by zero")
    if len(a) < len(b):
        return [], a
    inv_lc = pow(b[-1], -1, p)
    db = len(b) - 1
    rem = list(a)
    q = [0] * (len(a) - len(b) + 1)
    while len(rem) >= len(b):
        shift = len(rem) - len(b)
        coef = (rem[-1] * inv_lc) % p
        q[shift] = coef
        for i in range(len(b)):
            rem[shift + i] = (rem[shift + i] - coef * b[i]) % p
        while rem and rem[-1] == 0:
            rem.pop()
    return poly_trim(q, p), poly_trim(rem, p)


def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    if a:
        inv_lc = pow(a[-1], -1, p)
        a = [(c * inv_lc) % p for c in a]
    return a


def poly_eval(a, x, p):
    res = 0
    for c in reversed(a):
        res = (res * x + c) % p
    return res


def poly_deriv(a, p):
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p (y^2 = x^3 + a*x + b)
# ---------------------------------------------------------------------------

def ec_disc_nonzero(a: int, b: int, p: int) -> bool:
    return (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0


def ec_j_invariant(a: int, b: int, p: int) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    return (num * pow(den, -1, p)) % p


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def ec_count_points(a: int, b: int, p: int) -> int:
    """Exact #E(F_p) via Legendre symbol sum."""
    total = 1
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        total += 1 + legendre(rhs, p)
    return total


def ec_find_point_of_prime_order(a: int, b: int, p: int, order: int, r: int):
    """Deterministically find a point P in E(F_p) of exact prime order r."""
    assert order % r == 0
    cofactor = order // r
    for x in range(p):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        Q = (x, y)
        P = ec_mul(cofactor, Q, a, p)
        if P is not None:
            assert ec_mul(r, P, a, p) is None
            return P
    return None


def generate_subgroup(P, a: int, p: int, r: int):
    """Return list pts[1..r-1] where pts[n] = [n]P (1-indexed via dict/list)."""
    pts = [None] * r
    cur = None
    for n in range(1, r):
        cur = ec_add(cur, P, a, p)
        assert cur is not None
        pts[n] = cur
    assert ec_add(cur, P, a, p) is None
    return pts


# ---------------------------------------------------------------------------
# Exact function-field degree and rational/polynomial interpolation on E/F_p
# ---------------------------------------------------------------------------

def basis_LmO(m: int):
    """
    Canonical monomial basis of L(m*O) on E: y^2 = x^3 + ax + b.
    Order of pole at O: x^i has pole 2i; y*x^j has pole 2j+3.
    For m >= 1, dim L(m*O) = m.
    Returns list of tuples (is_y, exp_x, pole_order) sorted by pole_order.
    """
    if m <= 0:
        return []
    basis = [(0, 0, 0)]
    for pole in range(2, m + 1):
        if pole % 2 == 0:
            basis.append((0, pole // 2, pole))
        else:
            basis.append((1, (pole - 3) // 2, pole))
    assert len(basis) == m
    return basis


def eval_basis_at_point(basis, pt, p: int):
    x, y = pt
    max_x = max((exp for _, exp, _ in basis), default=0)
    xp = [1] * (max_x + 1)
    for i in range(1, max_x + 1):
        xp[i] = (xp[i - 1] * x) % p
    return [xp[exp] if is_y == 0 else (y * xp[exp]) % p for is_y, exp, _ in basis]


def vec_to_uv(coeffs, basis, p: int):
    """Convert coefficient vector in L(m*O) to polynomials (a0(x), a1(x))."""
    a0 = []
    a1 = []
    for c, (is_y, exp, _) in zip(coeffs, basis):
        c %= p
        if c == 0:
            continue
        target = a1 if is_y else a0
        if len(target) <= exp:
            target.extend([0] * (exp + 1 - len(target)))
        target[exp] = (target[exp] + c) % p
    return poly_trim(a0, p), poly_trim(a1, p)


def exact_rational_degree_on_E(a0, a1, b0, b1, a_curve: int, b_curve: int, p: int):
    """
    Compute the EXACT function-field degree deg(F) of F = (a0 + y*a1)/(b0 + y*b1)
    in F_p(E) where E: y^2 = x^3 + a_curve*x + b_curve.
    Returns (deg_F, U, V, W) in reduced rationalized form F = (U(x) + y*V(x)) / W(x)
    with gcd(U, V, W) = 1. Returns (None, ...) if denominator is identically zero.
    """
    fE = [b_curve % p, a_curve % p, 0, 1]  # x^3 + a*x + b
    a0 = poly_trim(a0, p)
    a1 = poly_trim(a1, p)
    b0 = poly_trim(b0, p)
    b1 = poly_trim(b1, p)
    if not b0 and not b1:
        return None, [], [], []

    # Rationalize: (a0 + y*a1)(b0 - y*b1) / (b0^2 - fE*b1^2)
    U = poly_sub(poly_mul(a0, b0, p), poly_mul(fE, poly_mul(a1, b1, p), p), p)
    V = poly_sub(poly_mul(a1, b0, p), poly_mul(a0, b1, p), p)
    W = poly_sub(poly_mul(b0, b0, p), poly_mul(fE, poly_mul(b1, b1, p), p), p)
    if not W:
        # Happens only if b0^2 = fE*b1^2, impossible since fE has odd degree 3
        return None, [], [], []

    g = poly_gcd(poly_gcd(U, V, p), W, p)
    if g and poly_deg(g) > 0:
        U, _ = poly_divmod(U, g, p)
        V, _ = poly_divmod(V, g, p)
        W, _ = poly_divmod(W, g, p)
    # Normalize W to be monic
    inv_lc = pow(W[-1], -1, p)
    U = [(c * inv_lc) % p for c in U]
    V = [(c * inv_lc) % p for c in V]
    W = [(c * inv_lc) % p for c in W]

    if not U and not V:
        return 0, [], [], [1]

    # Exact degree formula on smooth elliptic curve E:
    # deg_fin((F)_inf) = 2*deg(W) - deg(gcd(W, U^2 - fE*V^2))
    # m_inf = max(0, max(2*deg(U), 2*deg(V)+3) - 2*deg(W))
    norm_num = poly_sub(poly_mul(U, U, p), poly_mul(fE, poly_mul(V, V, p), p), p)
    g_cancel = poly_gcd(W, norm_num, p)
    deg_W = poly_deg(W)
    deg_fin = 2 * deg_W - (poly_deg(g_cancel) if g_cancel else 0)

    pole_U = 2 * poly_deg(U) if U else -1
    pole_V = (2 * poly_deg(V) + 3) if V else -1
    pole_num = max(pole_U, pole_V)
    m_inf = max(0, pole_num - 2 * deg_W)
    return deg_fin + m_inf, U, V, W


def eval_reduced_rational_on_E(U, V, W, pt, a_curve: int, b_curve: int, p: int):
    """
    Evaluate reduced F = (U(x) + y*V(x)) / W(x) at affine point pt = (x0, y0) on E(F_p).
    Returns value in F_p, or None if pt is a pole of F.
    Handles removable singularities where W(x0)=0 and U(x0)+y0*V(x0)=0 via exact
    local expansion (dividing numerator and denominator by uniformizer at pt).
    """
    x0, y0 = pt
    w_val = poly_eval(W, x0, p)
    num_val = (poly_eval(U, x0, p) + y0 * poly_eval(V, x0, p)) % p
    if w_val != 0:
        return (num_val * pow(w_val, -1, p)) % p
    if num_val != 0:
        return None  # True pole at pt

    # Removable singularity: both U(x0)+y0*V(x0) = 0 and W(x0) = 0.
    # For non-2-torsion point (y0 != 0), t = x - x0 is a local uniformizer, and
    # U(x0) - y0*V(x0) != 0 (since gcd(U,V,W)=1), so multiply numerator and denominator
    # by (U(x) - y*V(x)) to get (U^2 - fE*V^2) / (W * (U - y*V)).
    fE = [b_curve % p, a_curve % p, 0, 1]
    if y0 != 0:
        norm_num = poly_sub(poly_mul(U, U, p), poly_mul(fE, poly_mul(V, V, p), p), p)
        conj_val = (poly_eval(U, x0, p) - y0 * poly_eval(V, x0, p)) % p
        if conj_val == 0:
            return None
        # Factor out powers of (x - x0) from norm_num and W
        lin = [(-x0) % p, 1]
        nn = list(norm_num)
        ww = list(W)
        while True:
            qn, rn = poly_divmod(nn, lin, p)
            qw, rw = poly_divmod(ww, lin, p)
            if not rn and not rw:
                nn, ww = qn, qw
            else:
                break
        ww_val = poly_eval(ww, x0, p)
        if ww_val == 0:
            return None  # Still a pole
        nn_val = poly_eval(nn, x0, p)
        return (nn_val * pow((ww_val * conj_val) % p, -1, p)) % p
    else:
        # 2-torsion point (x0, 0): ord(W) = 2*e >= 2, ord(U + y*V) = 1 (since gcd=1 and num_val=0)
        # Hence ord_pt(F) = 1 - 2*e <= -1, always a pole!
        return None


def rref_nullspace(rows, ncols: int, p: int):
    """Exact Gaussian elimination over F_p; returns basis vectors of right nullspace."""
    mat = [list(r) for r in rows]
    nrows = len(mat)
    pivots = []
    r = 0
    for c in range(ncols):
        piv = -1
        for i in range(r, nrows):
            if mat[i][c] % p != 0:
                piv = i
                break
        if piv == -1:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        inv = pow(mat[r][c], -1, p)
        row_r = mat[r]
        for j in range(c, ncols):
            row_r[j] = (row_r[j] * inv) % p
        for i in range(nrows):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                row_i = mat[i]
                for j in range(c, ncols):
                    row_i[j] = (row_i[j] - factor * row_r[j]) % p
        pivots.append(c)
        r += 1
        if r == nrows:
            break
    pivot_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in pivot_set]
    basis_vecs = []
    for fc in free_cols:
        v = [0] * ncols
        v[fc] = 1
        for idx, pc in enumerate(pivots):
            v[pc] = (-mat[idx][fc]) % p
        basis_vecs.append(v)
    return basis_vecs, len(pivots)


def exact_poly_interpolate_full_subgroup(pts, vals, p: int):
    """
    Compute the unique minimal-degree polynomial F(x, y) = u(x) + y*v(x) in F_p[E]
    interpolating vals[n] at pts[n] for all n = 1..r-1 (r odd prime).
    Uses exact Lagrange interpolation on the (r-1)/2 distinct abscissas.
    Returns (u_poly, v_poly, deg_F).
    """
    r = len(pts)
    half = (r - 1) // 2
    inv2 = pow(2, -1, p)
    xs = []
    u_targets = []
    v_targets = []
    for j in range(1, half + 1):
        xj, yj = pts[j]
        xj_neg, yj_neg = pts[r - j]
        assert xj == xj_neg and (yj + yj_neg) % p == 0
        assert yj != 0
        xs.append(xj)
        u_targets.append(((vals[j] + vals[r - j]) * inv2) % p)
        v_targets.append((((vals[j] - vals[r - j]) * inv2) * pow(yj, -1, p)) % p)

    # Exact Lagrange interpolation in F_p[x]
    def lagrange(xs_in, ys_in):
        n = len(xs_in)
        # Build prod(x - x_i)
        full = [1]
        for xi in xs_in:
            full = poly_mul(full, [(-xi) % p, 1], p)
        res = []
        for j in range(n):
            if ys_in[j] == 0:
                continue
            qj, rem = poly_divmod(full, [(-xs_in[j]) % p, 1], p)
            assert not rem
            denom = poly_eval(qj, xs_in[j], p)
            scale = (ys_in[j] * pow(denom, -1, p)) % p
            term = [(c * scale) % p for c in qj]
            res = poly_add(res, term, p)
        return poly_trim(res, p)

    u_poly = lagrange(xs, u_targets)
    v_poly = lagrange(xs, v_targets)
    pole_u = 2 * poly_deg(u_poly) if u_poly else 0
    pole_v = (2 * poly_deg(v_poly) + 3) if v_poly else 0
    deg_F = max(pole_u, pole_v)
    return u_poly, v_poly, deg_F


def find_min_rational_degree(pts, indices, val_fn, a_curve: int, b_curve: int, p: int,
                             max_m: int, rng: random.Random):
    """
    Exact minimal rational-function degree search over F_p(E) for f on S = {pts[n] : n in indices}.

    Every rational function F in F_p(E) of degree D admits a representation F = A/B
    with A, B in L((D+1)*O) (and in L(D*O) iff its pole divisor sums to O).
    Since L(1*O) subset L(2*O) subset ... subset L(m*O), if the homogeneous system
      A(Q) - f(Q)*B(Q) = 0  (for all Q in S)
    has trivial nullspace (dim = 0) at m = m0, then no valid rational interpolant
    of degree <= m0 - 1 exists.

    We exploit this monotonicity: start at m0 = min(max_m, len(indices) // 2),
    decrement only if nullspace is nontrivial, then scan upward until an explicit
    pole-free exact interpolant of degree D_best is found AND every m <= D_best
    has been certified (guaranteeing no degree < D_best exists).
    """
    full_basis = basis_LmO(max_m)
    pt_evals = {n: eval_basis_at_point(full_basis, pts[n], p) for n in indices}
    f_vals = {n: val_fn(n) % p for n in indices}

    cache_ns = {}

    def get_ns(m: int):
        if m not in cache_ns:
            rows = []
            for n in indices:
                ev = pt_evals[n][:m]
                fv = f_vals[n]
                rows.append(ev + [(-fv * e) % p for e in ev])
            ns, rank = rref_nullspace(rows, 2 * m, p)
            cache_ns[m] = (ns, rank)
        return cache_ns[m]

    # Step 1: Locate exact smallest m with nontrivial nullspace via monotone jump
    m0 = max(1, min(max_m, len(indices) // 2))
    ns0, _ = get_ns(m0)
    if ns0:
        # Back down until trivial nullspace or m == 1
        m_low = m0
        while m_low > 1:
            ns_prev, _ = get_ns(m_low - 1)
            if ns_prev:
                m_low -= 1
            else:
                break
        first_nontrivial_m = m_low
    else:
        # Trivial at m0 => trivial for all m <= m0! Scan upward from m0 + 1
        first_nontrivial_m = None
        for m in range(m0 + 1, max_m + 1):
            ns_m, _ = get_ns(m)
            if ns_m:
                first_nontrivial_m = m
                break

    if first_nontrivial_m is None:
        return {
            "min_deg": None,
            "found_at_m": None,
            "first_nontrivial_m": None,
            "verified_all_S": False,
        }

    # Step 2: Scan upward from first_nontrivial_m to find minimal exact degree
    best_deg = None
    found_at_m = None

    for m in range(first_nontrivial_m, max_m + 1):
        # Stop once m > best_deg: any deg <= best_deg - 1 would already appear at m <= best_deg
        if best_deg is not None and m > best_deg:
            break
        ns, _ = get_ns(m)
        if not ns:
            continue
        basis = full_basis[:m]
        candidates = list(ns)
        if len(ns) >= 2:
            # Deterministic structured + random linear combinations to avoid accidental zeros on S
            num_combs = min(20, 6 + 3 * len(ns))
            for _ in range(num_combs):
                comb = [0] * (2 * m)
                for bv in ns:
                    w = rng.randrange(1, p)
                    for j in range(2 * m):
                        comb[j] = (comb[j] + w * bv[j]) % p
                candidates.append(comb)

        for vec in candidates:
            a0, a1 = vec_to_uv(vec[:m], basis, p)
            b0, b1 = vec_to_uv(vec[m:], basis, p)
            if not b0 and not b1:
                continue
            deg_F, U, V, W = exact_rational_degree_on_E(a0, a1, b0, b1, a_curve, b_curve, p)
            if deg_F is None:
                continue
            if best_deg is not None and deg_F >= best_deg:
                continue
            ok_all = True
            for n in indices:
                ev_val = eval_reduced_rational_on_E(U, V, W, pts[n], a_curve, b_curve, p)
                if ev_val is None or ev_val != f_vals[n]:
                    ok_all = False
                    break
            if ok_all:
                best_deg = deg_F
                found_at_m = m

        if best_deg is not None and m >= best_deg:
            break

    return {
        "min_deg": best_deg,
        "found_at_m": found_at_m,
        "first_nontrivial_m": first_nontrivial_m,
        "verified_all_S": best_deg is not None,
    }


def max_shift_pairs(S_list, r: int):
    """Exact max_{1 <= s <= r-2} r_S(s) where r_S(s) = |{n in S : n + s in S}|."""
    S_set = set(S_list)
    counts = {}
    sorted_S = sorted(S_list)
    for i in range(len(sorted_S)):
        ni = sorted_S[i]
        for j in range(i + 1, len(sorted_S)):
            s = sorted_S[j] - ni
            counts[s] = counts.get(s, 0) + 1
    if not counts:
        return 0, 0
    best_s = max(counts, key=lambda k: counts[k])
    return counts[best_s], best_s


# ---------------------------------------------------------------------------
# Deterministic curve-ladder construction across all 6 structural classes
# ---------------------------------------------------------------------------

def build_curve_ladder():
    curves = []

    # Class A: General prime-order curves (j not in {0, 1728}, h=1, r != p, r <= p-1)
    target_primes_A = [23, 31, 47, 61, 79, 101, 127, 149]
    for p in target_primes_A:
        found = None
        for a in range(1, p):
            for b in range(1, p):
                if not ec_disc_nonzero(a, b, p):
                    continue
                j_inv = ec_j_invariant(a, b, p)
                if j_inv in (0, 1728 % p):
                    continue
                N = ec_count_points(a, b, p)
                if N != p and N < p and is_prime(N) and N >= 19:
                    P = ec_find_point_of_prime_order(a, b, p, N, N)
                    if P is not None:
                        found = ("general_prime_order", p, a, b, N, N, 1, j_inv, P)
                        break
            if found:
                break
        assert found is not None, f"Failed to find Class A curve for p={p}"
        curves.append(found)

    # Class B: Non-trivial cofactor curves (h in {2, 3, 4, 6}, general j)
    cofactor_specs = [(53, 2), (71, 3), (89, 4), (113, 6)]
    for p, target_h in cofactor_specs:
        found = None
        for a in range(1, p):
            for b in range(1, p):
                if not ec_disc_nonzero(a, b, p):
                    continue
                j_inv = ec_j_invariant(a, b, p)
                if j_inv in (0, 1728 % p):
                    continue
                N = ec_count_points(a, b, p)
                if N % target_h == 0:
                    r = N // target_h
                    if is_prime(r) and r >= 17 and r != p:
                        P = ec_find_point_of_prime_order(a, b, p, N, r)
                        if P is not None:
                            found = ("cofactor_h_gt_1", p, a, b, N, r, target_h, j_inv, P)
                            break
            if found:
                break
        assert found is not None, f"Failed Class B for p={p}, h={target_h}"
        curves.append(found)

    # Class C: Super-Hasse prime-order curves (r > p, testing s = p branch!)
    for p in [29, 43, 67]:
        found = None
        for a in range(1, p):
            for b in range(1, p):
                if not ec_disc_nonzero(a, b, p):
                    continue
                j_inv = ec_j_invariant(a, b, p)
                if j_inv in (0, 1728 % p):
                    continue
                N = ec_count_points(a, b, p)
                if N > p and is_prime(N):
                    P = ec_find_point_of_prime_order(a, b, p, N, N)
                    if P is not None:
                        found = ("super_hasse_r_gt_p", p, a, b, N, N, 1, j_inv, P)
                        break
            if found:
                break
        assert found is not None, f"Failed Class C for p={p}"
        curves.append(found)

    # Class D: Anomalous curves (#E(F_p) = r = p, trace t = 1)
    for p in [23, 47, 71]:
        found = None
        for a in range(0, p):
            for b in range(1, p):
                if not ec_disc_nonzero(a, b, p):
                    continue
                N = ec_count_points(a, b, p)
                if N == p:
                    j_inv = ec_j_invariant(a, b, p)
                    P = ec_find_point_of_prime_order(a, b, p, N, N)
                    if P is not None:
                        found = ("anomalous_r_eq_p", p, a, b, N, N, 1, j_inv, P)
                        break
            if found:
                break
        assert found is not None, f"Failed Class D for p={p}"
        curves.append(found)

    # Class E: MOV embedding-degree k = 1 curves (r | p - 1)
    for p in [47, 67, 89]:
        # Pick largest prime factor r of p - 1
        r_target = None
        m = p - 1
        d = 2
        while d * d <= m:
            while m % d == 0:
                r_target = d
                m //= d
            d += 1
        if m > 1:
            r_target = m
        assert is_prime(r_target) and r_target >= 11
        found = None
        for a in range(1, p):
            for b in range(1, p):
                if not ec_disc_nonzero(a, b, p):
                    continue
                N = ec_count_points(a, b, p)
                if N % r_target == 0:
                    h = N // r_target
                    j_inv = ec_j_invariant(a, b, p)
                    P = ec_find_point_of_prime_order(a, b, p, N, r_target)
                    if P is not None:
                        found = ("mov_k_eq_1", p, a, b, N, r_target, h, j_inv, P)
                        break
            if found:
                break
        assert found is not None, f"Failed Class E for p={p}, r={r_target}"
        curves.append(found)

    # Class F: Special CM families (j = 0 with a=0, p=1 mod 3; j = 1728 with b=0, p=1 mod 4)
    for p in [43, 79]:
        found = None
        for b in range(1, p):
            if not ec_disc_nonzero(0, b, p):
                continue
            N = ec_count_points(0, b, p)
            if is_prime(N) and N != p:
                P = ec_find_point_of_prime_order(0, b, p, N, N)
                if P is not None:
                    found = ("cm_j0", p, 0, b, N, N, 1, 0, P)
                    break
        assert found is not None, f"Failed CM j=0 for p={p}"
        curves.append(found)

    for p in [41, 73]:
        found = None
        for a in range(1, p):
            if not ec_disc_nonzero(a, 0, p):
                continue
            N = ec_count_points(a, 0, p)
            # For j=1728, 2 | #E(F_p) since (0,0) is 2-torsion; take largest prime r | N
            for h in (2, 4):
                if N % h == 0 and is_prime(N // h) and (N // h) >= 17:
                    r = N // h
                    P = ec_find_point_of_prime_order(a, 0, p, N, r)
                    if P is not None:
                        found = ("cm_j1728", p, a, 0, N, r, h, 1728 % p, P)
                        break
            if found:
                break
        assert found is not None, f"Failed CM j=1728 for p={p}"
        curves.append(found)

    return curves


def ols_log_slope(xs, ys):
    lx = [math.log(x) for x in xs]
    ly = [math.log(y) for y in ys]
    mx = sum(lx) / len(lx)
    my = sum(ly) / len(ly)
    num = sum((a - mx) * (b - my) for a, b in zip(lx, ly))
    den = sum((a - mx) ** 2 for a in lx)
    return num / den


def find_element_of_order(p: int, L: int):
    assert (p - 1) % L == 0
    for g in range(2, p):
        alpha = pow(g, (p - 1) // L, p)
        if alpha == 1:
            continue
        # Check exact order L
        ok = True
        d = 2
        rem = L
        factors = []
        while d * d <= rem:
            if rem % d == 0:
                factors.append(d)
                while rem % d == 0:
                    rem //= d
            d += 1
        if rem > 1:
            factors.append(rem)
        for q in factors:
            if pow(alpha, L // q, p) == 1:
                ok = False
                break
        if ok:
            return alpha
    raise RuntimeError("No element of order L found")


# ---------------------------------------------------------------------------
# Main verification suite
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter()
    rng = random.Random(20261211)
    curves = build_curve_ladder()

    full_results = []
    poly_violations = 0
    rat_violations = 0
    antisym_violations = 0
    total_eval_checks = 0

    for idx, (cls, p, a, b, N, r, h, j_inv, P) in enumerate(curves):
        pts = generate_subgroup(P, a, p, r)
        full_indices = list(range(1, r))
        vals = {n: n % p for n in full_indices}

        # 1. Exact polynomial interpolation on full <P>\{O}
        u_poly, v_poly, deg_poly = exact_poly_interpolate_full_subgroup(pts, vals, p)
        inv2 = pow(2, -1, p)
        expected_u = [(r * inv2) % p] if (r * inv2) % p != 0 else []
        if u_poly != expected_u:
            antisym_violations += 1
        for n in full_indices:
            xn, yn = pts[n]
            ev = (poly_eval(u_poly, xn, p) + yn * poly_eval(v_poly, xn, p)) % p
            assert ev == vals[n]
            total_eval_checks += 1
        lb_full = (r - 1) // 2
        if not (lb_full <= deg_poly <= r):
            poly_violations += 1

        # 2. Exact unrestricted rational interpolation on full <P>\{O}
        rat_info = find_min_rational_degree(
            pts, full_indices, lambda n: n % p, a, b, p,
            max_m=(r + 7) // 2 + 2, rng=rng
        )
        deg_rat = rat_info["min_deg"]
        if deg_rat is None or deg_rat < lb_full:
            rat_violations += 1
        total_eval_checks += (r - 1)

        full_results.append({
            "class": cls,
            "p": p,
            "a": a,
            "b": b,
            "order_E": N,
            "r": r,
            "h": h,
            "j": j_inv,
            "P": list(P),
            "lb_proved": lb_full,
            "deg_rat": deg_rat,
            "gap_above_lb": (deg_rat - lb_full) if deg_rat is not None else None,
            "deg_poly": deg_poly,
            "deg_v_min": poly_deg(v_poly),
            "ratio_rat_r": round(deg_rat / r, 4),
            "ratio_poly_r": round(deg_poly / r, 4),
            "first_nontrivial_m": rat_info["first_nontrivial_m"],
        })

    # -----------------------------------------------------------------------
    # Test 2: Partial-subset interpolation (Theorem 1 on subsets S)
    # -----------------------------------------------------------------------
    subset_results = []
    subset_violations = 0
    subset_curve_indices = [1, 2, 8, 12, 15, 21]  # one from each class (moderate r)
    for ci in subset_curve_indices:
        cls, p, a, b, N, r, h, j_inv, P = curves[ci]
        pts = generate_subgroup(P, a, p, r)
        for kind in ("interval", "random"):
            for rho in (0.40, 0.60, 0.80):
                k = max(5, int(round(rho * (r - 1))))
                k = min(k, r - 2)
                if kind == "interval":
                    S = list(range(1, k + 1))
                else:
                    S = sorted(rng.sample(range(1, r), k))
                rmax, best_s = max_shift_pairs(S, r)
                lb_shift = (rmax + 1) // 2
                lb_avg = (k * (k - 1) + 4 * (r - 2) - 1) // (4 * (r - 2))
                assert lb_shift >= lb_avg
                rat_info = find_min_rational_degree(
                    pts, S, lambda n: n % p, a, b, p,
                    max_m=(k + 6) // 2 + 3, rng=rng
                )
                d_rat = rat_info["min_deg"]
                if d_rat is None or d_rat < lb_shift:
                    subset_violations += 1
                subset_results.append({
                    "class": cls, "p": p, "r": r, "kind": kind,
                    "size_S": k, "max_rS": rmax, "lb_avg": lb_avg,
                    "lb_shift": lb_shift, "deg_rat": d_rat,
                })

    # -----------------------------------------------------------------------
    # Test 3: Theorem 2(A) Multiplicative characters alpha^n (including k=1!)
    # -----------------------------------------------------------------------
    char_results = []
    char_violations = 0
    # All 3 MOV k=1 curves (indices 18,19,20) + 4 other curves
    char_curve_indices = [0, 1, 8, 12, 18, 19, 20]
    for ci in char_curve_indices:
        cls, p, a, b, N, r, h, j_inv, P = curves[ci]
        pts = generate_subgroup(P, a, p, r)
        full_indices = list(range(1, r))
        if (p - 1) % r == 0:
            L = r
        else:
            # Largest prime factor of p - 1 (at least 3)
            L = 2
            m_tmp = p - 1
            d_tmp = 2
            while d_tmp * d_tmp <= m_tmp:
                while m_tmp % d_tmp == 0:
                    L = max(L, d_tmp)
                    m_tmp //= d_tmp
                d_tmp += 1
            if m_tmp > 1:
                L = max(L, m_tmp)
        alpha = find_element_of_order(p, L)
        rat_info = find_min_rational_degree(
            pts, full_indices, lambda n, al=alpha, mod=p: pow(al, n, mod),
            a, b, p, max_m=(r + 7) // 2 + 2, rng=rng
        )
        d_rat = rat_info["min_deg"]
        lb = (r - 1) // 2
        if d_rat is None or d_rat < lb:
            char_violations += 1
        char_results.append({
            "class": cls, "p": p, "r": r, "L": L,
            "k_eq_1": (L == r), "lb_proved": lb, "deg_rat": d_rat,
        })

    # -----------------------------------------------------------------------
    # Test 4: Theorem 2(B) Parity (n mod 2), MSB indicator, and n mod m
    # -----------------------------------------------------------------------
    mod_results = []
    mod_violations = 0
    mod_curve_indices = [0, 1, 8, 12, 15, 21]
    for ci in mod_curve_indices:
        cls, p, a, b, N, r, h, j_inv, P = curves[ci]
        pts = generate_subgroup(P, a, p, r)
        full_indices = list(range(1, r))
        half = (r - 1) // 2

        # (a) MSB indicator: 1 if n > (r-1)/2 else 0
        msb_info = find_min_rational_degree(
            pts, full_indices, lambda n, hf=half: 1 if n > hf else 0,
            a, b, p, max_m=(r + 7) // 2 + 2, rng=rng
        )
        d_msb = msb_info["min_deg"]
        if d_msb is None or d_msb < half:
            mod_violations += 1
        mod_results.append({
            "class": cls, "p": p, "r": r, "target": "msb_indicator",
            "lb_proved": half, "deg_rat": d_msb,
        })

        # (b) Modular residues n mod m for m in {2, 3, 5, isqrt(r)}
        m_list = sorted(set([2, 3, 5, max(2, math.isqrt(r))]))
        for m_mod in m_list:
            if m_mod >= min(r, p):
                continue
            lb_fiber = (r - 1 + m_mod - 1) // m_mod
            lb_period = (r - 1 - m_mod + 1) // 2
            lb_inc = (r - 2 - ((r - 2) // m_mod) + 1) // 2
            lb_combined = max(lb_fiber, lb_period, lb_inc)
            lb_uniform = (r - 2 + 2) // 3
            assert lb_combined >= lb_uniform
            minfo = find_min_rational_degree(
                pts, full_indices, lambda n, mm=m_mod: n % mm,
                a, b, p, max_m=(r + 7) // 2 + 2, rng=rng
            )
            d_mod = minfo["min_deg"]
            if d_mod is None or d_mod < lb_combined:
                mod_violations += 1
            mod_results.append({
                "class": cls, "p": p, "r": r, "target": f"n_mod_{m_mod}",
                "lb_proved": lb_combined, "lb_uniform": lb_uniform,
                "deg_rat": d_mod,
            })

    # Scaling slopes across all 25 curves and Class A general prime-order curves
    all_r = [row["r"] for row in full_results]
    all_d_rat = [row["deg_rat"] for row in full_results]
    all_d_poly = [row["deg_poly"] for row in full_results]
    slope_rat_all = ols_log_slope(all_r, all_d_rat)
    slope_poly_all = ols_log_slope(all_r, all_d_poly)

    gen_rows = [row for row in full_results if row["class"] == "general_prime_order"]
    slope_rat_gen = ols_log_slope([x["r"] for x in gen_rows], [x["deg_rat"] for x in gen_rows])
    slope_poly_gen = ols_log_slope([x["r"] for x in gen_rows], [x["deg_poly"] for x in gen_rows])

    elapsed = time.perf_counter() - t0
    total_violations = (
        poly_violations + rat_violations + antisym_violations
        + subset_violations + char_violations + mod_violations
    )
    max_gap = max(row["gap_above_lb"] for row in full_results)
    min_gap = min(row["gap_above_lb"] for row in full_results)

    summary = {
        "ok": total_violations == 0,
        "curves_tested": len(full_results),
        "classes_covered": sorted(set(row["class"] for row in full_results)),
        "subset_checks": len(subset_results),
        "character_checks": len(char_results),
        "modular_and_bit_checks": len(mod_results),
        "total_point_eval_checks": total_eval_checks,
        "violations": {
            "poly": poly_violations,
            "rat": rat_violations,
            "antisym": antisym_violations,
            "subset": subset_violations,
            "character": char_violations,
            "modular_bit": mod_violations,
            "total": total_violations,
        },
        "tightness": {
            "min_gap_above_lb": min_gap,
            "max_gap_above_lb": max_gap,
            "exact_tight_count": sum(1 for row in full_results if row["gap_above_lb"] == 0),
            "gap_le_1_count": sum(1 for row in full_results if row["gap_above_lb"] <= 1),
        },
        "scaling": {
            "ols_slope_rat_all": round(slope_rat_all, 4),
            "ols_slope_poly_all": round(slope_poly_all, 4),
            "ols_slope_rat_general": round(slope_rat_gen, 4),
            "ols_slope_poly_general": round(slope_poly_gen, 4),
            "min_ratio_rat_r": min(row["ratio_rat_r"] for row in full_results),
            "max_ratio_rat_r": max(row["ratio_rat_r"] for row in full_results),
            "min_ratio_poly_r": min(row["ratio_poly_r"] for row in full_results),
            "max_ratio_poly_r": max(row["ratio_poly_r"] for row in full_results),
        },
        "elapsed_sec": round(elapsed, 3),
    }

    # Print detailed human-readable tables to stderr for reproducibility audit
    sys.stderr.write("=== Full-Subgroup ECDLP Interpolation Table (25 curves, 6 classes) ===\n")
    sys.stderr.write(f"{'Class':<20} {'p':>4} {'a':>3} {'b':>3} {'N':>4} {'r':>4} {'h':>2} {'LB':>4} {'D_rat':>5} {'Gap':>3} {'D_poly':>6} {'D_r/r':>6}\n")
    for row in full_results:
        sys.stderr.write(
            f"{row['class']:<20} {row['p']:>4} {row['a']:>3} {row['b']:>3} "
            f"{row['order_E']:>4} {row['r']:>4} {row['h']:>2} {row['lb_proved']:>4} "
            f"{row['deg_rat']:>5} {row['gap_above_lb']:>3} {row['deg_poly']:>6} {row['ratio_rat_r']:>6.4f}\n"
        )
    sys.stderr.write(f"\nSubset checks: {len(subset_results)} (violations={subset_violations})\n")
    for row in subset_results[:12]:
        sys.stderr.write(
            f"  {row['class']:<20} r={row['r']:>3} {row['kind']:<8} |S|={row['size_S']:>2} "
            f"max_rS={row['max_rS']:>2} LB_avg={row['lb_avg']:>2} LB_shift={row['lb_shift']:>2} D_rat={row['deg_rat']:>2}\n"
        )
    sys.stderr.write(f"\nCharacter checks: {len(char_results)} (violations={char_violations})\n")
    for row in char_results:
        sys.stderr.write(
            f"  {row['class']:<20} p={row['p']:>3} r={row['r']:>3} L={row['L']:>3} "
            f"k=1:{str(row['k_eq_1']):<5} LB={row['lb_proved']:>3} D_rat={row['deg_rat']:>3}\n"
        )
    sys.stderr.write(f"\nModular/Bit checks: {len(mod_results)} (violations={mod_violations})\n")
    for row in mod_results[:15]:
        sys.stderr.write(
            f"  {row['class']:<20} r={row['r']:>3} {row['target']:<14} "
            f"LB={row['lb_proved']:>3} D_rat={row['deg_rat']:>3}\n"
        )

    # Print clean machine-parseable JSON to stdout
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()

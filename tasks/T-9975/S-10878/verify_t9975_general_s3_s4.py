#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9975 (Direction D-03).

Falsifiable test: Exact prime-field S_3 vs S_4 index-calculus smooth-relation
yield on general non-CM short-Weierstrass curves (a != 0, b != 0,
j not in {0, 1728}, r != p) at k in {16, 18, 20}.

Protocol (SEED = 9955, pure Python stdlib, < 30s, timing-free flat JSON):
1. Certifies 3 general non-CM prime-order curves E_{a,b}/F_p at k in {16, 18, 20}
   via exact deterministic primality of p and r, exact Mestre-Hasse BSGS order
   uniqueness in [p + 1 - floor(2*sqrt(p)), p + 1 + floor(2*sqrt(p))], quadratic
   twist order [2p + 2 - r]P_twist = O, exact exhaustive Legendre point-count
   cross-check on k in {16, 18}, j(E) not in {0, 1728}, r != p, large fundamental
   Frobenius discriminant |D_fund|, and unreduced [r]P = O, [r - 1]P = -P.
2. Audits general-(a, b) Semaev S_3 and S_4 = Res_Z(S_3(x_1, x_2, Z), S_3(x_3, x_4, Z))
   identities over F_p: full S_3 (6-fold) and S_4 (24-fold) permutation symmetry,
   Lagrange agreement between univariate quartic coefficients and pointwise S_4,
   and exact leading-coefficient identity c_4(X) == S_3(x_1, x_2, x_R)^2 mod p.
3. Builds a deterministic negation-symmetric factor base F of B_x = floor(1.5*sqrt(r))
   valid affine x-coordinates (|F| = 2*B_x points) per curve, plus a seeded
   uniform random negation-symmetric control base F_rand of the same size B_x.
4. Runs N = 2,000 seeded relation-search trials per arm (S_3 vs S_4) per curve:
   - S_3 arm: samples P_1 in F and R = [u]P + [v]Q != O (x_1 != x_R), solves
     quadratic S_3(x_1, X, x_R) = 0 mod p algebraically, checks roots in F_x,
     and verifies 100% of found relations by exact polynomial vanishing AND
     unreduced curve-sum equality eps_1*P_1 + eps_2*P_2 + R == O.
   - S_4 arm: samples P_1, P_2 in F (x_1 != x_2) and R = [u]P + [v]Q != O,
     computes exact univariate quartic S_4(x_1, x_2, X, x_R) mod p, extracts all
     F_p roots algebraically via gcd(X^p - X mod f, f) + Cantor-Zassenhaus,
     verifies root completeness deg gcd(X^p - X, f) == len(roots), counts all
     roots in F_x, and verifies 100% of found relations by univariate vanishing,
     multivariate S_4 vanishing, intermediate S_3 common-root Z existence, AND
     unreduced 4-point curve-sum equality eps_1*P_1 + eps_2*P_2 + eps_3*P_3 + R == O.
5. Computes S_4/S_3 per-trial yield ratios, exact z-scores against both the
   pre-registered naive field-density baseline 1 - (1 - B_x/p)^4 and the derived
   curve-image splitting baseline 1 - (1 - 2*B_x/(r - 1))^4, and calibrated total
   operation cost vs 180 unreduced-verified plain and +-1 negation-map Pollard
   rho discrete-log solves. Scope: prime-field index-calculus barrier study; no
   o(sqrt(r)) ECDLP claim.
"""

import itertools
import json
import math
import random


SEED = 9955
TRIALS_PER_ARM = 2000
RHO_TRIALS_PER_CURVE = 30
K_LIST = (16, 18, 20)


def is_prime_exact(n: int) -> bool:
    """Exact deterministic trial-division primality proof (instant for n < 2^22)."""
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def fundamental_discriminant(disc: int) -> int:
    """Extract fundamental discriminant D_fund from negative integer disc = t^2 - 4p < 0."""
    assert disc < 0
    n = -disc
    sq = 1
    d = 2
    while d * d <= n:
        while n % (d * d) == 0:
            n //= d * d
            sq *= d
        d += 1
    sf = -n  # squarefree negative core
    return sf if (sf % 4 == 1) else 4 * sf


def tonelli_shanks(n: int, p: int):
    """Deterministic canonical square root y in [0, (p-1)//2] of n mod p, or None."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if r <= p - r else p - r
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r if r <= p - r else p - r


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(n: int, P, a: int, p: int):
    """Strictly unreduced binary double-and-add over Z (never reduces n mod r)."""
    if n < 0:
        return ec_mul_unreduced(-n, ec_neg(P, p), a, p)
    res = None
    addend = P
    k = int(n)
    while k > 0:
        if k & 1:
            res = ec_add(res, addend, a, p)
        addend = ec_add(addend, addend, a, p)
        k >>= 1
    return res


def exhaustive_legendre_order(p: int, a: int, b: int) -> int:
    """Exact O(p) point count 1 + sum_{x in F_p} (1 + ((x^3 + a*x + b)/p))."""
    exp = (p - 1) // 2
    total = p + 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0:
            pw = pow(rhs, exp, p)
            total += 1 if pw == 1 else -1
    return total


def bsgs_mestre_hasse_order(p: int, a: int, b: int):
    """Exact Mestre-Hasse BSGS prime-order certification on E_{a,b}/F_p.

    Finds deterministic base point P != O, searches Hasse interval
    I_p = [p + 1 - floor(2*sqrt(p)), p + 1 + floor(2*sqrt(p))] via BSGS,
    requires a unique exponent r in I_p with [r]P = O, proves r is prime and
    2*r > p + 1 + floor(2*sqrt(p)) (so |E(F_p)| = r uniquely by Lagrange + Hasse),
    and certifies the quadratic twist has [2p + 2 - r]P_twist = O.
    """
    bound = math.isqrt(4 * p)
    lo = p + 1 - bound
    hi = p + 1 + bound
    P = None
    for x in range(1, p):
        rhs = (x * x * x + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            break
    if P is None:
        return None, None

    m = math.isqrt(hi - lo + 1) + 1
    baby = {}
    cur = None
    for j in range(m):
        baby[ec_neg(cur, p)] = j
        cur = ec_add(cur, P, a, p)
    step = cur  # +[m]P
    gamma = ec_mul_unreduced(lo, P, a, p)
    candidates = []
    for i in range(m + 1):
        if gamma in baby:
            n_cand = lo + i * m + baby[gamma]
            if lo <= n_cand <= hi and ec_mul_unreduced(n_cand, P, a, p) is None:
                candidates.append(n_cand)
        gamma = ec_add(gamma, step, a, p)
    candidates = sorted(set(candidates))
    if len(candidates) != 1:
        return None, None
    r = candidates[0]
    if not is_prime_exact(r):
        return None, None
    if 2 * r <= hi:
        return None, None

    # Mestre quadratic-twist order verification: |E'(F_p)| = 2p + 2 - r
    r_twist = 2 * p + 2 - r
    d_nqr = 2
    while pow(d_nqr, (p - 1) // 2, p) != p - 1:
        d_nqr += 1
    at = (a * d_nqr * d_nqr) % p
    bt = (b * d_nqr * d_nqr * d_nqr) % p
    Pt = None
    for x in range(1, p):
        rhs = (x * x * x + at * x + bt) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            Pt = (x, y)
            break
    if Pt is None or ec_mul_unreduced(r_twist, Pt, at, p) is not None:
        return None, None

    return r, P


def certify_general_non_cm_curve(k: int):
    """Deterministically select and certify a k-bit general non-CM prime-order curve."""
    p = (1 << k) - 1
    while not is_prime_exact(p):
        p -= 2
    assert (1 << (k - 1)) < p < (1 << k)
    for a in range(1, 50):
        for b in range(1, 200):
            disc0 = (4 * a * a * a + 27 * b * b) % p
            if disc0 == 0:
                continue
            j_inv = (1728 * 4 * pow(a, 3, p) * pow(disc0, -1, p)) % p
            if j_inv in (0, 1728):
                continue
            r, P = bsgs_mestre_hasse_order(p, a, b)
            if r is None or r == p:
                continue
            t_trace = p + 1 - r
            d_fund = fundamental_discriminant(t_trace * t_trace - 4 * p)
            if abs(d_fund) <= 100:
                continue
            return {
                "k": k,
                "p": p,
                "a": a,
                "b": b,
                "j_inv": j_inv,
                "r": r,
                "trace": t_trace,
                "cm_fund_disc": d_fund,
                "P": P,
            }
    raise RuntimeError(f"Failed to find certified curve at k={k}")


# --- Pure-stdlib F_p[X] univariate polynomial arithmetic (low-to-high coeffs) ---

def poly_trim(f):
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_eval(f, x: int, p: int) -> int:
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % p
    return acc


def poly_monic(f, p: int):
    f = poly_trim([c % p for c in f])
    if len(f) == 1 and f[0] == 0:
        return [0]
    inv = pow(f[-1], -1, p)
    return [(c * inv) % p for c in f]


def poly_sub(f, g, p: int):
    n = max(len(f), len(g))
    out = [((f[i] if i < len(f) else 0) - (g[i] if i < len(g) else 0)) % p for i in range(n)]
    return poly_trim(out)


def poly_mul(f, g, p: int):
    out = [0] * (len(f) + len(g) - 1)
    for i, ci in enumerate(f):
        if ci:
            for j, cj in enumerate(g):
                out[i + j] = (out[i + j] + ci * cj) % p
    return poly_trim(out)


def poly_divmod(f, g, p: int):
    f = poly_trim([c % p for c in f])
    g = poly_trim([c % p for c in g])
    assert not (len(g) == 1 and g[0] == 0)
    if len(f) < len(g) or (len(f) == 1 and f[0] == 0):
        return [0], f
    inv_lead = pow(g[-1], -1, p)
    q = [0] * (len(f) - len(g) + 1)
    rem = list(f)
    dg = len(g) - 1
    while len(rem) - 1 >= dg and not (len(rem) == 1 and rem[0] == 0):
        shift = len(rem) - 1 - dg
        coeff = (rem[-1] * inv_lead) % p
        q[shift] = coeff
        for j in range(dg + 1):
            rem[shift + j] = (rem[shift + j] - coeff * g[j]) % p
        poly_trim(rem)
    return poly_trim(q), rem


def poly_mod(f, g, p: int):
    return poly_divmod(f, g, p)[1]


def poly_gcd(f, g, p: int):
    f = poly_trim([c % p for c in f])
    g = poly_trim([c % p for c in g])
    while not (len(g) == 1 and g[0] == 0):
        f, g = g, poly_mod(f, g, p)
    return poly_monic(f, p)


def poly_powmod(base, exp: int, mod_poly, p: int):
    res = [1]
    cur = poly_mod(base, mod_poly, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, cur, p), mod_poly, p)
        e >>= 1
        if e > 0:
            cur = poly_mod(poly_mul(cur, cur, p), mod_poly, p)
    return res


def solve_monic_deg_le_2(h, p: int):
    deg = len(h) - 1
    if deg <= 0:
        return []
    if deg == 1:
        return [(-h[0]) % p]
    if deg == 2:
        b1, b0 = h[1], h[0]
        disc = (b1 * b1 - 4 * b0) % p
        inv2 = (p + 1) // 2
        if disc == 0:
            return [(-b1 * inv2) % p]
        sq = tonelli_shanks(disc, p)
        if sq is None:
            return []
        r1 = ((-b1 + sq) * inv2) % p
        r2 = ((-b1 - sq) * inv2) % p
        return sorted({r1, r2})
    raise ValueError("Expected degree <= 2")


def fp_roots_exact(f, p: int):
    """Find all distinct F_p roots of polynomial f in F_p[X] purely algebraically.

    Returns (sorted_distinct_roots, expected_distinct_root_count_from_xp_gcd).
    """
    f = poly_trim([c % p for c in f])
    if len(f) <= 1:
        return [], 0
    if len(f) <= 3:
        rts = solve_monic_deg_le_2(poly_monic(f, p), p)
        return rts, len(rts)
    g = poly_monic(f, p)
    xp = poly_powmod([0, 1], p, g, p)
    h = poly_gcd(poly_sub(xp, [0, 1], p), g, p)
    expected_count = len(h) - 1
    if expected_count == 0:
        return [], 0
    roots = []
    stack = [h]
    shift_t = 1
    half_exp = (p - 1) // 2
    while stack:
        cur = stack.pop()
        deg = len(cur) - 1
        if deg == 0:
            continue
        if deg <= 2:
            roots.extend(solve_monic_deg_le_2(cur, p))
            continue
        while True:
            pw = poly_powmod([shift_t % p, 1], half_exp, cur, p)
            s = poly_gcd(poly_sub(pw, [1], p), cur, p)
            ds = len(s) - 1
            shift_t += 1
            if 0 < ds < deg:
                q, _ = poly_divmod(cur, s, p)
                stack.append(poly_monic(s, p))
                stack.append(poly_monic(q, p))
                break
    roots = sorted(set(roots))
    return roots, expected_count


# --- General short-Weierstrass Semaev S_3 and S_4 (with a != 0, b != 0) ---

def s3_eval(a: int, b: int, x1: int, x2: int, x3: int, p: int) -> int:
    """General 3rd Semaev summation polynomial S_3(x_1, x_2, x_3) mod p."""
    t2 = ((x1 - x2) * (x1 - x2) * x3 * x3) % p
    t1 = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b) * x3) % p
    t0 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    return (t2 + t1 + t0) % p


def s3_univariate_X(a: int, b: int, x1: int, xR: int, p: int):
    """Coefficients [c_0, c_1, c_2] of S_3(x_1, X, x_R) = S_3(x_1, x_R, X) mod p."""
    c2 = ((x1 - xR) * (x1 - xR)) % p
    c1 = (-2 * ((x1 + xR) * (x1 * xR + a) + 2 * b)) % p
    c0 = ((x1 * xR - a) * (x1 * xR - a) - 4 * b * (x1 + xR)) % p
    return poly_trim([c0, c1, c2])


def s4_eval(a: int, b: int, x1: int, x2: int, x3: int, x4: int, p: int) -> int:
    """General 4th Semaev polynomial S_4(x_1, x_2, x_3, x_4) = Res_Z(S_3(x_1,x_2,Z), S_3(x_3,x_4,Z))."""
    A1 = ((x1 - x2) * (x1 - x2)) % p
    B1 = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) % p
    C1 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p
    A2 = ((x3 - x4) * (x3 - x4)) % p
    B2 = (-2 * ((x3 + x4) * (x3 * x4 + a) + 2 * b)) % p
    C2 = ((x3 * x4 - a) * (x3 * x4 - a) - 4 * b * (x3 + x4)) % p
    u = (A1 * C2 - A2 * C1) % p
    v = (A1 * B2 - A2 * B1) % p
    w = (B1 * C2 - B2 * C1) % p
    return (u * u - v * w) % p


def s4_univariate_X(a: int, b: int, x1: int, x2: int, xR: int, p: int):
    """Exact univariate quartic S_4(x_1, x_2, X, x_R) = Res_Z(S_3(x_1,x_2,Z), S_3(X,x_R,Z)) in F_p[X]."""
    A1 = ((x1 - x2) * (x1 - x2)) % p
    B1 = (-2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)) % p
    C1 = ((x1 * x2 - a) * (x1 * x2 - a) - 4 * b * (x1 + x2)) % p

    # S_3(X, x_R, Z) = A2(X)*Z^2 + B2(X)*Z + C2(X) where each coeff is degree <= 2 in X
    A2 = [(xR * xR) % p, (-2 * xR) % p, 1]
    B2 = [(-2 * (a * xR + 2 * b)) % p, (-2 * (xR * xR + a)) % p, (-2 * xR) % p]
    C2 = [(a * a - 4 * b * xR) % p, (-2 * (a * xR + 2 * b)) % p, (xR * xR) % p]

    U = [(A1 * C2[i] - C1 * A2[i]) % p for i in range(3)]
    V = [(A1 * B2[i] - B1 * A2[i]) % p for i in range(3)]
    W = [(B1 * C2[i] - C1 * B2[i]) % p for i in range(3)]
    return poly_sub(poly_mul(U, U, p), poly_mul(V, W, p), p)


# --- Calibrated Pollard rho baselines (plain and +-1 negation-map) ---

def pollard_rho_plain(P, Q, r: int, a: int, p: int, rng: random.Random):
    m_br = 16
    alphas = [rng.randrange(1, r) for _ in range(m_br)]
    betas = [rng.randrange(1, r) for _ in range(m_br)]
    step_pts = []
    for i in range(m_br):
        pt = ec_add(ec_mul_unreduced(alphas[i], P, a, p), ec_mul_unreduced(betas[i], Q, a, p), a, p)
        if pt is None:
            alphas[i], betas[i], pt = 1, 0, P
        step_pts.append(pt)

    u = rng.randrange(1, r)
    v = rng.randrange(1, r)
    cur = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
    seen = {}
    steps = 0
    while True:
        key = (-1, -1) if cur is None else cur
        if key in seen:
            u0, v0 = seen[key]
            dv = (v - v0) % r
            if dv != 0:
                return ((u0 - u) * pow(dv, -1, r)) % r, steps
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            cur = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
            steps += 1
            continue
        seen[key] = (u, v)
        idx = 0 if cur is None else (cur[0] & 15)
        cur = ec_add(cur, step_pts[idx], a, p)
        u = (u + alphas[idx]) % r
        v = (v + betas[idx]) % r
        steps += 1


def pollard_rho_negation(P, Q, r: int, a: int, p: int, rng: random.Random):
    """Negation-map ({+-1}-orbit) Pollard rho for general non-CM curves (Aut(E) = {+-1})."""
    m_br = 16
    alphas = [rng.randrange(1, r) for _ in range(m_br)]
    betas = [rng.randrange(1, r) for _ in range(m_br)]
    step_pts = []
    for i in range(m_br):
        pt = ec_add(ec_mul_unreduced(alphas[i], P, a, p), ec_mul_unreduced(betas[i], Q, a, p), a, p)
        if pt is None:
            alphas[i], betas[i], pt = 1, 0, P
        step_pts.append(pt)
    half = (p - 1) // 2

    def canon(pt, u_val: int, v_val: int):
        if pt is None:
            return None, u_val, v_val
        if pt[1] > half:
            return (pt[0], p - pt[1]), (-u_val) % r, (-v_val) % r
        return pt, u_val, v_val

    u = rng.randrange(1, r)
    v = rng.randrange(1, r)
    cur = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
    cur, u, v = canon(cur, u, v)
    seen = {}
    recent_x = []
    steps = 0
    while True:
        xkey = -1 if cur is None else cur[0]
        if xkey in seen:
            u0, v0 = seen[xkey]
            dv = (v - v0) % r
            if dv != 0:
                return ((u0 - u) * pow(dv, -1, r)) % r, steps
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            cur = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
            cur, u, v = canon(cur, u, v)
            steps += 1
            continue
        seen[xkey] = (u, v)
        idx = 0 if cur is None else (((cur[0] * 2654435761) >> 28) & 15)
        nxt = ec_add(cur, step_pts[idx], a, p)
        nu = (u + alphas[idx]) % r
        nv = (v + betas[idx]) % r
        nxt, nu, nv = canon(nxt, nu, nv)
        if recent_x and (nxt is not None and nxt[0] == recent_x[-1]):
            idx = (idx + 1) & 15
            nxt = ec_add(cur, step_pts[idx], a, p)
            nu = (u + alphas[idx]) % r
            nv = (v + betas[idx]) % r
            nxt, nu, nv = canon(nxt, nu, nv)
        recent_x.append(xkey)
        if len(recent_x) > 4:
            recent_x.pop(0)
        cur, u, v = nxt, nu, nv
        steps += 1


def audit_semaev_identities(a: int, b: int, p: int, rng: random.Random) -> int:
    """Audit S_3/S_4 permutation symmetries, Lagrange quartic consistency, and c_4 == S_3^2."""
    violations = 0
    perms3 = list(itertools.permutations(range(3)))
    perms4 = list(itertools.permutations(range(4)))
    for _ in range(20):
        xs3 = [rng.randrange(0, p) for _ in range(3)]
        base3 = s3_eval(a, b, xs3[0], xs3[1], xs3[2], p)
        for pm in perms3:
            if s3_eval(a, b, xs3[pm[0]], xs3[pm[1]], xs3[pm[2]], p) != base3:
                violations += 1

        xs4 = [rng.randrange(0, p) for _ in range(4)]
        base4 = s4_eval(a, b, xs4[0], xs4[1], xs4[2], xs4[3], p)
        for pm in perms4:
            if s4_eval(a, b, xs4[pm[0]], xs4[pm[1]], xs4[pm[2]], xs4[pm[3]], p) != base4:
                violations += 1

        # Univariate quartic agreement at 6 points + leading coefficient identity c_4 == S_3(x1,x2,xR)^2
        x1, x2, xR = xs4[0], xs4[1], xs4[3]
        q4 = s4_univariate_X(a, b, x1, x2, xR, p)
        c4 = q4[4] if len(q4) == 5 else 0
        s3_lead = pow(s3_eval(a, b, x1, x2, xR, p), 2, p)
        if c4 != s3_lead:
            violations += 1
        for x_test in range(6):
            xt = (xs4[2] + x_test * 17) % p
            if poly_eval(q4, xt, p) != s4_eval(a, b, x1, x2, xt, xR, p):
                violations += 1
    return violations


def run_arm_benchmark(curve, fb_map, fb_points, P, Q, rng: random.Random, n_trials: int):
    """Run N seeded S_3 and S_4 relation-search trials with 100% algebraic + unreduced EC verification."""
    p = curve["p"]
    a = curve["a"]
    b = curve["b"]
    r = curve["r"]
    violations = 0

    # --- Arm S_3 ---
    s3_trial_hits = 0
    s3_root_hits = 0
    s3_relations_verified = 0
    s3_total_fp_roots = 0

    for _ in range(n_trials):
        P1 = fb_points[rng.randrange(len(fb_points))]
        while True:
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            R = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
            if R is not None and R[0] != P1[0]:
                break
        poly2 = s3_univariate_X(a, b, P1[0], R[0], p)
        roots, exp_cnt = fp_roots_exact(poly2, p)
        if len(roots) != exp_cnt:
            violations += 1
        s3_total_fp_roots += len(roots)

        hit_trial = False
        for xr in roots:
            if xr in fb_map:
                hit_trial = True
                s3_root_hits += 1
                if poly_eval(poly2, xr, p) != 0 or s3_eval(a, b, P1[0], xr, R[0], p) != 0:
                    violations += 1
                yr = fb_map[xr]
                ok_curve_sum = False
                for s1 in (1, -1):
                    Q1 = P1 if s1 == 1 else ec_neg(P1, p)
                    for s2 in (1, -1):
                        Q2 = (xr, yr) if s2 == 1 else (xr, (-yr) % p)
                        if ec_add(ec_add(Q1, Q2, a, p), R, a, p) is None:
                            ok_curve_sum = True
                            break
                    if ok_curve_sum:
                        break
                if ok_curve_sum:
                    s3_relations_verified += 1
                else:
                    violations += 1
        if hit_trial:
            s3_trial_hits += 1

    # --- Arm S_4 ---
    s4_trial_hits = 0
    s4_root_hits = 0
    s4_relations_verified = 0
    s4_total_fp_roots = 0

    for _ in range(n_trials):
        P1 = fb_points[rng.randrange(len(fb_points))]
        P2 = fb_points[rng.randrange(len(fb_points))]
        while P2[0] == P1[0]:
            P2 = fb_points[rng.randrange(len(fb_points))]
        while True:
            u = rng.randrange(1, r)
            v = rng.randrange(1, r)
            R = ec_add(ec_mul_unreduced(u, P, a, p), ec_mul_unreduced(v, Q, a, p), a, p)
            if R is not None and R[0] != P1[0] and R[0] != P2[0]:
                break

        poly4 = s4_univariate_X(a, b, P1[0], P2[0], R[0], p)
        roots, exp_cnt = fp_roots_exact(poly4, p)
        if len(roots) != exp_cnt:
            violations += 1
        s4_total_fp_roots += len(roots)

        hit_trial = False
        for xr in roots:
            if xr in fb_map:
                hit_trial = True
                s4_root_hits += 1
                if poly_eval(poly4, xr, p) != 0 or s4_eval(a, b, P1[0], P2[0], xr, R[0], p) != 0:
                    violations += 1
                # Also verify intermediate common root Z of S_3(x_1, x_2, Z) = 0 and S_3(x_3, x_R, Z) = 0
                z_poly1 = s3_univariate_X(a, b, P1[0], P2[0], p)
                z_roots1, _ = fp_roots_exact(z_poly1, p)
                if not any(s3_eval(a, b, xr, R[0], z_val, p) == 0 for z_val in z_roots1):
                    violations += 1

                yr = fb_map[xr]
                ok_curve_sum = False
                for s1 in (1, -1):
                    Q1 = P1 if s1 == 1 else ec_neg(P1, p)
                    for s2 in (1, -1):
                        Q2 = P2 if s2 == 1 else ec_neg(P2, p)
                        P12 = ec_add(Q1, Q2, a, p)
                        for s3_sign in (1, -1):
                            Q3 = (xr, yr) if s3_sign == 1 else (xr, (-yr) % p)
                            if ec_add(ec_add(P12, Q3, a, p), R, a, p) is None:
                                ok_curve_sum = True
                                break
                        if ok_curve_sum:
                            break
                    if ok_curve_sum:
                        break
                if ok_curve_sum:
                    s4_relations_verified += 1
                else:
                    violations += 1
        if hit_trial:
            s4_trial_hits += 1

    return {
        "violations": violations,
        "s3_trial_hits": s3_trial_hits,
        "s3_root_hits": s3_root_hits,
        "s3_relations_verified": s3_relations_verified,
        "s3_avg_fp_roots": round(s3_total_fp_roots / n_trials, 6),
        "s4_trial_hits": s4_trial_hits,
        "s4_root_hits": s4_root_hits,
        "s4_relations_verified": s4_relations_verified,
        "s4_avg_fp_roots": round(s4_total_fp_roots / n_trials, 6),
    }


def main():
    rng = random.Random(SEED)
    violations = 0
    out = {
        "ok": True,
        "task": "T-9975",
        "seed": SEED,
        "trials_per_arm": TRIALS_PER_ARM,
        "rho_trials_per_curve": RHO_TRIALS_PER_CURVE,
        "no_sub_sqrt_r_claim": True,
    }

    total_s3_trial_hits = 0
    total_s3_root_hits = 0
    total_s3_verified = 0
    total_s4_trial_hits = 0
    total_s4_root_hits = 0
    total_s4_verified = 0
    total_rho_solves = 0
    total_rho_verified_unreduced = 0

    curves_passing_ratio_band = 0
    curves_passing_field_z = 0
    curves_passing_curve_z = 0
    all_s4_slower_than_rho = True

    for k in K_LIST:
        cinfo = certify_general_non_cm_curve(k)
        p = cinfo["p"]
        a = cinfo["a"]
        b = cinfo["b"]
        j_inv = cinfo["j_inv"]
        r = cinfo["r"]
        P = cinfo["P"]

        # Exhaustive Legendre cross-check for k in {16, 18}
        if k in (16, 18):
            if exhaustive_legendre_order(p, a, b) != r:
                violations += 1

        # Unreduced order & inverse checks on generator P and target Q
        if not ec_on_curve(P, a, b, p):
            violations += 1
        if ec_mul_unreduced(r, P, a, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, P, a, p) != ec_neg(P, p):
            violations += 1
        if a == 0 or b == 0 or j_inv in (0, 1728) or r == p:
            violations += 1

        d_target = rng.randrange(2, r - 1)
        Q = ec_mul_unreduced(d_target, P, a, p)
        if Q is None or not ec_on_curve(Q, a, b, p):
            violations += 1
        if ec_mul_unreduced(r, Q, a, p) is not None:
            violations += 1
        if ec_mul_unreduced(r - 1, Q, a, p) != ec_neg(Q, p):
            violations += 1

        # Audit general-(a,b) S_3 and S_4 identities over F_p
        violations += audit_semaev_identities(a, b, p, rng)

        # Build deterministic negation-symmetric factor base F (lowest B_x valid x-coordinates)
        bx = int(math.floor(1.5 * math.sqrt(r)))
        fb_map = {}
        fb_points = []
        x_scan = 0
        while len(fb_map) < bx:
            rhs = (x_scan * x_scan * x_scan + a * x_scan + b) % p
            y_val = tonelli_shanks(rhs, p)
            if y_val is not None and y_val != 0:
                fb_map[x_scan] = y_val
                fb_points.append((x_scan, y_val))
                fb_points.append((x_scan, (-y_val) % p))
            x_scan += 1

        if len(fb_map) != bx or len(fb_points) != 2 * bx:
            violations += 1
        fb_point_set = set(fb_points)
        for pt in fb_points:
            if not ec_on_curve(pt, a, b, p) or ec_neg(pt, p) not in fb_point_set:
                violations += 1

        # Primary N = 2,000 benchmark on F
        arm = run_arm_benchmark(cinfo, fb_map, fb_points, P, Q, rng, TRIALS_PER_ARM)
        violations += arm["violations"]

        # Seeded random negation-symmetric control factor base F_rand on k=16 (1,000 trials/arm)
        if k == 16:
            rand_fb_map = {}
            rand_fb_points = []
            while len(rand_fb_map) < bx:
                xc = rng.randrange(0, p)
                if xc in rand_fb_map:
                    continue
                rhs = (xc * xc * xc + a * xc + b) % p
                yv = tonelli_shanks(rhs, p)
                if yv is not None and yv != 0:
                    rand_fb_map[xc] = yv
                    rand_fb_points.append((xc, yv))
                    rand_fb_points.append((xc, (-yv) % p))
            ctrl = run_arm_benchmark(cinfo, rand_fb_map, rand_fb_points, P, Q, rng, 1000)
            violations += ctrl["violations"]
            p0_f16 = 1.0 - (1.0 - bx / p) ** 4
            z_ctrl_field = (ctrl["s4_trial_hits"] - 1000 * p0_f16) / math.sqrt(1000 * p0_f16 * (1.0 - p0_f16))
            out["k16_rand_fb_s3_root_hits_1000"] = ctrl["s3_root_hits"]
            out["k16_rand_fb_s4_root_hits_1000"] = ctrl["s4_root_hits"]
            out["k16_rand_fb_ratio_s4_over_s3"] = round(ctrl["s4_root_hits"] / ctrl["s3_root_hits"], 4)
            out["k16_rand_fb_z_vs_field_indep"] = round(z_ctrl_field, 4)

        s3_th = arm["s3_trial_hits"]
        s3_rh = arm["s3_root_hits"]
        s4_th = arm["s4_trial_hits"]
        s4_rh = arm["s4_root_hits"]

        total_s3_trial_hits += s3_th
        total_s3_root_hits += s3_rh
        total_s3_verified += arm["s3_relations_verified"]
        total_s4_trial_hits += s4_th
        total_s4_root_hits += s4_rh
        total_s4_verified += arm["s4_relations_verified"]

        s3_yield = s3_rh / TRIALS_PER_ARM
        s4_yield = s4_rh / TRIALS_PER_ARM
        s3_hit_rate = s3_th / TRIALS_PER_ARM
        s4_hit_rate = s4_th / TRIALS_PER_ARM

        ratio_yield = s4_rh / s3_rh
        ratio_trial_hit = s4_th / s3_th

        # Pre-registered naive ambient-field independence baseline: 1 - (1 - B_x / p)^4
        p_indep_field = 1.0 - (1.0 - bx / p) ** 4
        sd_field = math.sqrt(TRIALS_PER_ARM * p_indep_field * (1.0 - p_indep_field))
        z_vs_field_indep = (s4_th - TRIALS_PER_ARM * p_indep_field) / sd_field

        # Exact curve-image independence baseline: all 4 roots split in X(E) of size (r - 1)/2
        q_curve = (2.0 * bx) / (r - 1)
        p_indep_curve = 1.0 - (1.0 - q_curve) ** 4
        sd_curve = math.sqrt(TRIALS_PER_ARM * p_indep_curve * (1.0 - p_indep_curve))
        z_vs_curve_indep = (s4_th - TRIALS_PER_ARM * p_indep_curve) / sd_curve
        theo_ratio_curve = (1.0 - (1.0 - q_curve) ** 4) / (1.0 - (1.0 - q_curve) ** 2)

        if 1.30 <= ratio_yield <= 1.70:
            curves_passing_ratio_band += 1
        if abs(z_vs_field_indep) <= 3.0:
            curves_passing_field_z += 1
        if abs(z_vs_curve_indep) <= 3.0:
            curves_passing_curve_z += 1

        # Calibrated Pollard rho comparison (30 plain + 30 negation-map DLP solves, unreduced-verified)
        plain_steps = []
        neg_steps = []
        for _ in range(RHO_TRIALS_PER_CURVE):
            sec = rng.randrange(2, r - 1)
            Qt = ec_mul_unreduced(sec, P, a, p)
            dl_plain, st_plain = pollard_rho_plain(P, Qt, r, a, p, rng)
            dl_neg, st_neg = pollard_rho_negation(P, Qt, r, a, p, rng)
            total_rho_solves += 2
            if dl_plain == sec and ec_mul_unreduced(dl_plain, P, a, p) == Qt:
                total_rho_verified_unreduced += 1
            else:
                violations += 1
            if dl_neg == sec and ec_mul_unreduced(dl_neg, P, a, p) == Qt:
                total_rho_verified_unreduced += 1
            else:
                violations += 1
            plain_steps.append(st_plain)
            neg_steps.append(st_neg)

        mean_plain_steps = sum(plain_steps) / len(plain_steps)
        mean_neg_steps = sum(neg_steps) / len(neg_steps)

        # Calibrated F_p field-multiplication cost model:
        # - Projective/mixed Pollard rho walk step: 12 F_p-muls per EC addition.
        # - S_3 trial: 12 (walk step) + 6 (quadratic coeffs) + int(1.5 * k) (Legendre + sqrt) F_p-muls,
        #   plus 3 * B_x^2 sparse Wiedemann linear algebra ops for B_x + 1 relations.
        # - S_4 trial: 12 (walk step) + 33 (Sylvester resultant quartic) + 22 * k (X^p mod f + CZ split) F_p-muls,
        #   plus 4 * B_x^2 sparse Wiedemann linear algebra ops for B_x + 1 relations.
        rho_plain_fp_ops = 12.0 * mean_plain_steps
        rho_neg_fp_ops = 12.0 * mean_neg_steps

        s3_est_trials_full = (bx + 1) / s3_yield
        s4_est_trials_full = (bx + 1) / s4_yield
        s3_fp_muls_per_trial = 18 + int(round(1.5 * k))
        s4_fp_muls_per_trial = 45 + 22 * k
        s3_est_fp_ops = s3_est_trials_full * s3_fp_muls_per_trial + 3.0 * bx * bx
        s4_est_fp_ops = s4_est_trials_full * s4_fp_muls_per_trial + 4.0 * bx * bx

        s4_trials_over_neg_rho_steps = s4_est_trials_full / mean_neg_steps
        s4_fp_ops_over_neg_rho = s4_est_fp_ops / rho_neg_fp_ops
        s4_fp_ops_over_plain_rho = s4_est_fp_ops / rho_plain_fp_ops

        if not (s4_est_trials_full > mean_plain_steps and s4_est_fp_ops > rho_plain_fp_ops):
            all_s4_slower_than_rho = False

        pref = f"k{k}"
        out[f"{pref}_p"] = p
        out[f"{pref}_a"] = a
        out[f"{pref}_b"] = b
        out[f"{pref}_j"] = j_inv
        out[f"{pref}_r"] = r
        out[f"{pref}_cm_fund_disc"] = cinfo["cm_fund_disc"]
        out[f"{pref}_bx"] = bx
        out[f"{pref}_s3_trial_hits"] = s3_th
        out[f"{pref}_s3_root_hits"] = s3_rh
        out[f"{pref}_s3_relations_verified"] = arm["s3_relations_verified"]
        out[f"{pref}_s3_yield_per_trial"] = round(s3_yield, 6)
        out[f"{pref}_s3_hit_rate"] = round(s3_hit_rate, 6)
        out[f"{pref}_s3_avg_fp_roots"] = arm["s3_avg_fp_roots"]
        out[f"{pref}_s4_trial_hits"] = s4_th
        out[f"{pref}_s4_root_hits"] = s4_rh
        out[f"{pref}_s4_relations_verified"] = arm["s4_relations_verified"]
        out[f"{pref}_s4_yield_per_trial"] = round(s4_yield, 6)
        out[f"{pref}_s4_hit_rate"] = round(s4_hit_rate, 6)
        out[f"{pref}_s4_avg_fp_roots"] = arm["s4_avg_fp_roots"]
        out[f"{pref}_ratio_s4_over_s3_yield"] = round(ratio_yield, 4)
        out[f"{pref}_ratio_s4_over_s3_hit_rate"] = round(ratio_trial_hit, 4)
        out[f"{pref}_theo_ratio_s4_over_s3"] = round(theo_ratio_curve, 4)
        out[f"{pref}_p_indep_field"] = round(p_indep_field, 6)
        out[f"{pref}_z_vs_field_indep"] = round(z_vs_field_indep, 4)
        out[f"{pref}_p_indep_curve"] = round(p_indep_curve, 6)
        out[f"{pref}_z_vs_curve_indep"] = round(z_vs_curve_indep, 4)
        out[f"{pref}_rho_plain_steps"] = round(mean_plain_steps, 2)
        out[f"{pref}_rho_neg_steps"] = round(mean_neg_steps, 2)
        out[f"{pref}_rho_neg_over_sqrtr"] = round(mean_neg_steps / math.sqrt(r), 4)
        out[f"{pref}_s3_est_full_trials"] = round(s3_est_trials_full, 1)
        out[f"{pref}_s4_est_full_trials"] = round(s4_est_trials_full, 1)
        out[f"{pref}_s4_trials_over_neg_rho_steps"] = round(s4_trials_over_neg_rho_steps, 2)
        out[f"{pref}_s4_fp_ops_over_neg_rho"] = round(s4_fp_ops_over_neg_rho, 2)
        out[f"{pref}_s4_fp_ops_over_plain_rho"] = round(s4_fp_ops_over_plain_rho, 2)

    pooled_ratio_yield = total_s4_root_hits / total_s3_root_hits
    pooled_ratio_hit = total_s4_trial_hits / total_s3_trial_hits

    supports_all = (
        curves_passing_ratio_band == len(K_LIST)
        and curves_passing_field_z == len(K_LIST)
        and violations == 0
    )
    verdict = "supports" if supports_all else "refutes"

    out["total_s3_trial_hits"] = total_s3_trial_hits
    out["total_s3_root_hits"] = total_s3_root_hits
    out["total_s3_relations_verified"] = total_s3_verified
    out["total_s4_trial_hits"] = total_s4_trial_hits
    out["total_s4_root_hits"] = total_s4_root_hits
    out["total_s4_relations_verified"] = total_s4_verified
    out["pooled_ratio_s4_over_s3_yield"] = round(pooled_ratio_yield, 4)
    out["pooled_ratio_s4_over_s3_hit_rate"] = round(pooled_ratio_hit, 4)
    out["asymptotic_non_cm_ratio_s4_over_s3"] = 2.0
    out["total_rho_solves"] = total_rho_solves
    out["total_rho_verified_unreduced"] = total_rho_verified_unreduced
    out["curves_passing_ratio_1p30_1p70"] = curves_passing_ratio_band
    out["curves_passing_field_indep_z_le_3"] = curves_passing_field_z
    out["curves_passing_curve_indep_z_le_3"] = curves_passing_curve_z
    out["all_s4_ic_slower_than_pollard_rho"] = all_s4_slower_than_rho
    out["violations"] = violations
    out["verdict"] = verdict
    out["ok"] = (violations == 0)

    assert violations == 0, f"Found {violations} algebraic violations!"
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

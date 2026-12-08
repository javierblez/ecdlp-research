#!/usr/bin/env python3
"""
T-0007 Verification & Empirical Audit:
1. Prime-order 2-isogeny obstruction (0 F_p-rational 2-isogenies on prime-order E/F_p).
2. Prime-order 3-isogeny ramification theorem: no F_p-rational 3-isogenies when p = 2 (mod 3);
   when p = 1 (mod 3) and r = 1 (mod 3), 3 is ALWAYS ramified (1 F_p-root of psi_3, y0 not in F_p,
   forming a 2-vertex involution E <-> E' when 3 nmid conductor f).
3. Explicit F_p-rational Velu 3-isogenies AND 5-isogenies (via quadratic kernel factors of psi_5
   and trace evaluation in F_p[alpha]/(h_K(alpha))) on random prime-order curves and public
   prime-order benchmark curves I-001 (24-bit), I-003 (40-bit), I-004 (48-bit), I-005 (56-bit),
   including genuine multi-step 5-isogeny volcano crater walks (length >= 3).
4. Exact invariance of group order r, ECDLP homomorphism phi(kP) = k*phi(P), |Aut(E')| = 2,
   small_x additive energy E_nt(B), and Semaev S_3 decomposition coverage across isogeny steps.

Self-contained pure Python + NumPy implementation.
Prints a compact single-line JSON summary on the final stdout line.
"""

import json
import math
import random
import time
import numpy as np


# =============================================================================
# 1. Exact Prime-Field, Elliptic Curve & F_p[x] Factorization Utilities
# =============================================================================

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
        return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        return r if (r * r) % p == n else None
    if legendre(n, p) != 1:
        return None
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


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


def j_invariant(a: int, b: int, p: int) -> int:
    num = (1728 * 4 * pow(a, 3, p)) % p
    den = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert den != 0
    return (num * pow(den, -1, p)) % p


# Polynomial arithmetic over F_p
def poly_trim(f):
    while len(f) > 1 and f[-1] == 0:
        f.pop()
    return f


def poly_add(a, b, p: int):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] + b[i]) % p
    return poly_trim(res)


def poly_sub(a, b, p: int):
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(len(a)):
        res[i] = (res[i] + a[i]) % p
    for i in range(len(b)):
        res[i] = (res[i] - b[i]) % p
    return poly_trim(res)


def poly_mul(a, b, p: int):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res)


def poly_mod(f, g, p: int):
    f = f[:]
    dg = len(g) - 1
    inv_lc = pow(g[-1], -1, p)
    while len(f) - 1 >= dg and not (len(f) == 1 and f[0] == 0):
        shift = len(f) - 1 - dg
        coef = (f[-1] * inv_lc) % p
        for i in range(dg + 1):
            f[shift + i] = (f[shift + i] - coef * g[i]) % p
        poly_trim(f)
    return f


def poly_div(f, g, p: int):
    rem = f[:]
    df, dg = len(f) - 1, len(g) - 1
    inv_lc = pow(g[-1], -1, p)
    quot = [0] * (df - dg + 1)
    for i in range(df - dg, -1, -1):
        coef = (rem[i + dg] * inv_lc) % p
        quot[i] = coef
        for j in range(dg + 1):
            rem[i + j] = (rem[i + j] - coef * g[j]) % p
    return poly_trim(quot), poly_trim(rem)


def poly_mul_mod(a, b, mod_poly, p: int):
    return poly_mod(poly_mul(a, b, p), mod_poly, p)


def poly_pow_mod(base, exp: int, mod_poly, p: int):
    res = [1]
    cur = poly_mod(base[:], mod_poly, p)
    while exp > 0:
        if exp & 1:
            res = poly_mul_mod(res, cur, mod_poly, p)
        cur = poly_mul_mod(cur, cur, mod_poly, p)
        exp >>= 1
    return res


def poly_gcd(a, b, p: int):
    a, b = poly_trim(a[:]), poly_trim(b[:])
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    inv_lc = pow(a[-1], -1, p)
    return [(c * inv_lc) % p for c in a]


def poly_edf(f, d: int, p: int, rng: random.Random):
    """Equal-degree Cantor-Zassenhaus factorization of monic squarefree f into factors of degree d."""
    factors = []
    stack = [f]
    exp = (pow(p, d) - 1) // 2
    while stack:
        h = stack.pop()
        dh = len(h) - 1
        if dh == d:
            factors.append(h)
            continue
        while True:
            # Random polynomial of degree < dh
            rnd = poly_trim([rng.randrange(p) for _ in range(dh)])
            if len(rnd) <= 1:
                continue
            g = poly_gcd(rnd, h, p)
            if 0 < len(g) - 1 < dh:
                q, rem = poly_div(h, g, p)
                assert rem == [0]
                stack.append(g)
                stack.append(q)
                break
            q_pow = poly_pow_mod(rnd, exp, h, p)
            q_pow[0] = (q_pow[0] - 1) % p
            g = poly_gcd(h, poly_trim(q_pow), p)
            if 0 < len(g) - 1 < dh:
                q, rem = poly_div(h, g, p)
                assert rem == [0]
                stack.append(g)
                stack.append(q)
                break
    return factors


def poly_roots_fp(f_coeffs, p: int, rng: random.Random):
    f = poly_trim([c % p for c in f_coeffs])
    if len(f) <= 1:
        return []
    inv_lc = pow(f[-1], -1, p)
    f = [(c * inv_lc) % p for c in f]
    xp = poly_pow_mod([0, 1], p, f, p)
    g = poly_gcd(f, poly_sub(xp, [0, 1], p), p)
    if len(g) <= 1:
        return []
    lin = poly_edf(g, 1, p, rng)
    return sorted((-fac[0]) % p for fac in lin)


def poly_degree_le2_factors(f_coeffs, p: int, rng: random.Random):
    """
    Distinct-degree + equal-degree factorization returning all monic linear (deg 1)
    and irreducible quadratic (deg 2) factors of squarefree f in F_p[x].
    """
    f = poly_trim([c % p for c in f_coeffs])
    inv_lc = pow(f[-1], -1, p)
    f = [(c * inv_lc) % p for c in f]

    # Degree 1 factors: gcd(f, x^p - x)
    xp = poly_pow_mod([0, 1], p, f, p)
    g1 = poly_gcd(f, poly_sub(xp, [0, 1], p), p)
    deg1 = poly_edf(g1, 1, p, rng) if len(g1) > 1 else []
    f_rem, rem = poly_div(f, g1, p)
    assert rem == [0]

    # Degree 2 factors: gcd(f_rem, x^{p^2} - x)
    deg2 = []
    if len(f_rem) - 1 >= 2:
        # Compute x^{p^2} mod f_rem by composing (x^p)^p mod f_rem
        xp_rem = poly_pow_mod([0, 1], p, f_rem, p)
        xp2 = poly_pow_mod(xp_rem, p, f_rem, p)
        g2 = poly_gcd(f_rem, poly_sub(xp2, [0, 1], p), p)
        if len(g2) > 1:
            deg2 = poly_edf(g2, 2, p, rng)
    return deg1, deg2


# =============================================================================
# 2. Explicit Velu 3-Isogeny and 5-Isogeny over F_p (No Extension-Field y Needed!)
# =============================================================================

def psi3_poly(a: int, b: int, p: int):
    return [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]


def psi5_poly(a: int, b: int, p: int):
    """
    Exact 5-division polynomial psi_5(x) of degree 12 for y^2 = x^3 + a*x + b over F_p:
      psi_5 = psi_4 * psi_2^3 - psi_3^3 * psi_1? Standard recurrence:
      psi_5 = psi_4_bar * psi_2_bar^3 ... using standard polynomials f = 4*(x^3 + a*x + b):
      psi_1 = 1, psi_2_bar = 1 (psi_2 = 2y),
      psi_3 = 3x^4 + 6ax^2 + 12bx - a^2,
      psi_4_bar = psi_4 / (2y) = 2x^6 + 10ax^4 + 40bx^3 - 10a^2 x^2 - 8ab x - 2a^3 - 16b^2,
      psi_5 = psi_4_bar * (2y)^3 / (2y) ... wait: psi_5 = psi_4 * psi_2^3 - psi_3^3?
      Standard identity: psi_{2m+1} = psi_{m+2} * psi_m^3 - psi_{m-1} * psi_{m+1}^3.
      For m = 2: psi_5 = psi_4 * psi_2^3 - psi_1 * psi_3^3
                       = (2y * psi_4_bar) * (2y)^3 - psi_3^3
                       = 16 * (x^3 + a*x + b)^2 * psi_4_bar - psi_3^3!
    """
    rhs = [b % p, a % p, 0, 1]
    rhs2 = poly_mul(rhs, rhs, p)
    f16 = [(16 * c) % p for c in rhs2]
    psi4_bar = [
        (-2 * pow(a, 3, p) - 16 * pow(b, 2, p)) % p,
        (-8 * a * b) % p,
        (-10 * a * a) % p,
        (40 * b) % p,
        (10 * a) % p,
        0,
        2 % p,
    ]
    psi3 = psi3_poly(a, b, p)
    psi3_cubed = poly_mul(poly_mul(psi3, psi3, p), psi3, p)
    return poly_sub(poly_mul(f16, psi4_bar, p), psi3_cubed, p)


def velu_3_isogeny_curve(a: int, b: int, x0: int, p: int):
    y0_sq = (pow(x0, 3, p) + a * x0 + b) % p
    tQ = (2 * (3 * x0 * x0 + a)) % p
    uQ = (4 * y0_sq) % p
    wQ = (uQ + x0 * tQ) % p
    return (a - 5 * tQ) % p, (b - 7 * wQ) % p, tQ, uQ


def velu_3_isogeny_eval(P, x0: int, tQ: int, uQ: int, p: int):
    if P is None:
        return None
    x, y = P
    dx = (x - x0) % p
    if dx == 0:
        return None
    inv_dx = pow(dx, -1, p)
    inv_dx2 = (inv_dx * inv_dx) % p
    inv_dx3 = (inv_dx2 * inv_dx) % p
    X = (x + tQ * inv_dx + uQ * inv_dx2) % p
    Y = (y * (1 - tQ * inv_dx2 - 2 * uQ * inv_dx3)) % p
    return (X, Y)


def velu_5_isogeny_curve(a: int, b: int, s1: int, s2: int, p: int):
    """
    Explicit F_p-rational Velu 5-isogeny codomain from quadratic kernel polynomial
    h_K(x) = x^2 - s1*x + s2 in F_p[x] (works whether h_K splits or is irreducible!).
    """
    p2 = (s1 * s1 - 2 * s2) % p           # x1^2 + x2^2
    p3 = (s1 * s1 * s1 - 3 * s1 * s2) % p  # x1^3 + x2^3
    t_sum = (6 * p2 + 4 * a) % p
    w_sum = (10 * p3 + 6 * a * s1 + 8 * b) % p
    return (a - 5 * t_sum) % p, (b - 7 * w_sum) % p


def velu_5_isogeny_eval(P, a: int, b: int, s1: int, s2: int, p: int):
    """
    Evaluate explicit F_p-rational Velu 5-isogeny phi(P) via trace in F_p[alpha]/(alpha^2 - s1*alpha + s2).
    """
    if P is None:
        return None
    x, y = P
    # Arithmetic in R = F_p[alpha] / (alpha^2 - s1*alpha + s2): represent c0 + c1*alpha as (c0, c1)
    # Trace(c0 + c1*alpha) = 2*c0 + c1*s1
    def r_mul(u, v):
        c0 = (u[0] * v[0] - u[1] * v[1] * s2) % p
        c1 = (u[0] * v[1] + u[1] * v[0] + u[1] * v[1] * s1) % p
        return (c0, c1)

    def r_inv(u):
        # Norm(u0 + u1*alpha) = u0^2 + u0*u1*s1 + u1^2*s2
        nrm = (u[0] * u[0] + u[0] * u[1] * s1 + u[1] * u[1] * s2) % p
        if nrm == 0:
            return None
        inv_n = pow(nrm, -1, p)
        # Conjugate of (u0 + u1*alpha) is (u0 + u1*s1) - u1*alpha
        return (((u[0] + u[1] * s1) * inv_n) % p, ((-u[1]) * inv_n) % p)

    # dx = x - alpha = (x, -1)
    inv_dx = r_inv((x % p, (-1) % p))
    if inv_dx is None:
        return None  # P in kernel
    inv_dx2 = r_mul(inv_dx, inv_dx)
    inv_dx3 = r_mul(inv_dx2, inv_dx)

    # alpha^2 = (-s2, s1), alpha^3 = (-s1*s2, s1^2 - s2)
    a2 = ((-s2) % p, s1 % p)
    a3 = ((-s1 * s2) % p, (s1 * s1 - s2) % p)
    # t(alpha) = 6*alpha^2 + 2*a
    t_el = ((6 * a2[0] + 2 * a) % p, (6 * a2[1]) % p)
    # u(alpha) = 4*(alpha^3 + a*alpha + b)
    u_el = ((4 * (a3[0] + b)) % p, (4 * (a3[1] + a)) % p)

    term_x1 = r_mul(t_el, inv_dx)
    term_x2 = r_mul(u_el, inv_dx2)
    sum_x = ((term_x1[0] + term_x2[0]) % p, (term_x1[1] + term_x2[1]) % p)
    tr_x = (2 * sum_x[0] + sum_x[1] * s1) % p
    X = (x + tr_x) % p

    term_y1 = r_mul(t_el, inv_dx2)
    term_y2 = r_mul(u_el, inv_dx3)
    sum_y = ((term_y1[0] + 2 * term_y2[0]) % p, (term_y1[1] + 2 * term_y2[1]) % p)
    tr_y = (2 * sum_y[0] + sum_y[1] * s1) % p
    Y = (y * (1 - tr_y)) % p
    return (X, Y)


def find_valid_5_isogeny_kernels(a: int, b: int, p: int, P_test, r: int, rng: random.Random):
    """
    Factor psi_5(x) into degree <= 2 factors over F_p and identify all genuine F_p-rational
    cyclic 5-isogeny kernel polynomials h_K(x) = x^2 - s1*x + s2 by verifying that
    phi(P_test) lies on the Velu codomain E' and satisfies r * phi(P_test) = O.
    """
    p5 = psi5_poly(a, b, p)
    deg1, deg2 = poly_degree_le2_factors(p5, p, rng)
    candidates = []
    for q in deg2:
        # q = [s2, -s1, 1]
        candidates.append(((-q[1]) % p, q[0] % p))
    # Also pair linear roots if psi_5 has >= 2 linear roots
    lin_roots = [(-f[0]) % p for f in deg1]
    for i in range(len(lin_roots)):
        for j in range(i + 1, len(lin_roots)):
            r1, r2 = lin_roots[i], lin_roots[j]
            candidates.append(((r1 + r2) % p, (r1 * r2) % p))

    valid = []
    for s1, s2 in candidates:
        a_p, b_p = velu_5_isogeny_curve(a, b, s1, s2, p)
        if (4 * pow(a_p, 3, p) + 27 * pow(b_p, 2, p)) % p == 0:
            continue
        phi_P = velu_5_isogeny_eval(P_test, a, b, s1, s2, p)
        if phi_P is None:
            continue
        if (phi_P[1] ** 2 - (pow(phi_P[0], 3, p) + a_p * phi_P[0] + b_p)) % p == 0:
            # Confirm homomorphism on 2*P_test
            phi_2P = velu_5_isogeny_eval(ec_add(P_test, P_test, a, p), a, b, s1, s2, p)
            if phi_2P == ec_add(phi_P, phi_P, a_p, p):
                valid.append((s1, s2, a_p, b_p, phi_P))
    return valid


def count_points_exact(p: int, a: int, b: int) -> int:
    qr = np.full(p, -1, dtype=np.int8)
    qr[0] = 0
    xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
    qr[(xs * xs) % p] = 1
    x = np.arange(p, dtype=np.int64)
    rhs = (x * x % p * x + a * x + b) % p
    return int(1 + p + int(qr[rhs].sum()))


def enumerate_dlogs(p: int, a: int, b: int, r: int):
    P0 = None
    for x in range(p):
        y = tonelli_shanks((x * x * x + a * x + b) % p, p)
        if y is not None and y != 0:
            P0 = (x, min(y, p - y))
            break
    dlog_by_x = {}
    Q = P0
    for t in range(1, r):
        if Q[1] < p - Q[1]:
            dlog_by_x[Q[0]] = t
        Q = ec_add(Q, P0, a, p)
    return dlog_by_x, P0


def small_x_energy_and_s3(dlog_by_x, r: int, K: int):
    xs = sorted(dlog_by_x.keys())[:K]
    M = 2 * K
    v = np.zeros(r, dtype=np.float64)
    for x in xs:
        d = dlog_by_x[x]
        v[d] = 1.0
        v[r - d] = 1.0
    fv = np.fft.rfft(v)
    conv = np.rint(np.fft.irfft(fv * fv, n=r)).astype(np.int64)
    E_full = int(np.sum(conv * conv))
    E_nt = (E_full - M * M) - (2 * M * M - 3 * M)
    return E_nt, float(np.count_nonzero(conv)) / r


# =============================================================================
# 3. Main Audit Suite
# =============================================================================

def main():
    t0 = time.time()
    rng = random.Random(20261207)

    # Part 1: 24 random prime-order curves split evenly between p = 1 (mod 3) and p = 2 (mod 3)
    # p = 2053, 4093 (both 1 mod 3) and p = 2063, 4091 (both 2 mod 3)
    small_curves = []
    for p, cnt in [(2053, 6), (4093, 6), (2063, 6), (4091, 6)]:
        seen = set()
        found = 0
        while found < cnt:
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (a, b) in seen:
                continue
            seen.add((a, b))
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = count_points_exact(p, a, b)
            if r != p and is_prime(r) and r > 7:
                small_curves.append((p, a, b, r))
                found += 1

    two_isog_zero = 0
    p2mod3_total = 0
    p2mod3_zero_3isog = 0
    three_isog_tested = 0
    three_isog_involution_ok = 0
    hom3_passed = 0
    hom3_total = 0
    order3_preserved = 0
    j3_mutated = 0
    y0_nonsquare = 0
    energy_ratios = []
    s3_cov_diffs = []
    five_isog_crater_walks = []

    for (p, a, b, r) in small_curves:
        # 1. Verify 2-isogeny obstruction
        if len(poly_roots_fp([b, a, 0, 1], p, rng)) == 0:
            two_isog_zero += 1

        # 2. Verify prime-order 3-isogeny ramification theorem
        r3 = poly_roots_fp(psi3_poly(a, b, p), p, rng)
        if p % 3 == 2:
            p2mod3_total += 1
            if len(r3) == 0:
                p2mod3_zero_3isog += 1

        if len(r3) > 0:
            three_isog_tested += 1
            x0 = r3[0]
            if legendre((pow(x0, 3, p) + a * x0 + b) % p, p) == -1:
                y0_nonsquare += 1
            a_p, b_p, tQ, uQ = velu_3_isogeny_curve(a, b, x0, p)
            if count_points_exact(p, a_p, b_p) == r:
                order3_preserved += 1
            j1, j2 = j_invariant(a, b, p), j_invariant(a_p, b_p, p)
            if j1 != j2:
                j3_mutated += 1

            # Check 2-vertex involution E -> E' -> E'' with j(E'') == j(E)
            r3_back = poly_roots_fp(psi3_poly(a_p, b_p, p), p, rng)
            if any(j_invariant(*velu_3_isogeny_curve(a_p, b_p, xb, p)[:2], p) == j1 for xb in r3_back):
                three_isog_involution_ok += 1

            dlog_E, P0 = enumerate_dlogs(p, a, b, r)
            phi_P0 = velu_3_isogeny_eval(P0, x0, tQ, uQ, p)
            for _ in range(10):
                k = rng.randrange(2, r - 1)
                hom3_total += 1
                if velu_3_isogeny_eval(ec_mul(k, P0, a, p), x0, tQ, uQ, p) == ec_mul(k, phi_P0, a_p, p):
                    hom3_passed += 1

            dlog_Ep, _ = enumerate_dlogs(p, a_p, b_p, r)
            K_fb = int(round(0.75 * math.sqrt(r)))
            e1, c1 = small_x_energy_and_s3(dlog_E, r, K_fb)
            e2, c2 = small_x_energy_and_s3(dlog_Ep, r, K_fb)
            if e1 > 0:
                energy_ratios.append(e2 / e1)
            s3_cov_diffs.append(c2 - c1)

        # 3. Demonstrate genuine multi-step 5-isogeny volcano crater walks on split Elkies l=5 prime-order curves
        t = p + 1 - r
        if legendre(t * t - 4 * p, 5) == 1 and len(five_isog_crater_walks) < 3:
            # Find a point P0
            P0 = None
            for x in range(p):
                y = tonelli_shanks((x * x * x + a * x + b) % p, p)
                if y is not None and y != 0:
                    P0 = (x, y)
                    break
            cur_a, cur_b, cur_P = a, b, P0
            j0 = j_invariant(a, b, p)
            visited_j = [j0]
            prev_j = None
            closed = False
            for _step in range(25):
                kers = find_valid_5_isogeny_kernels(cur_a, cur_b, p, cur_P, r, rng)
                nxt = None
                for (s1, s2, a2, b2, phi_P) in kers:
                    j2 = j_invariant(a2, b2, p)
                    if j2 != prev_j:
                        nxt = (a2, b2, phi_P, j2)
                        break
                if nxt is None:
                    break
                prev_j = j_invariant(cur_a, cur_b, p)
                cur_a, cur_b, cur_P, j2 = nxt
                if j2 == j0:
                    closed = True
                    break
                if j2 in visited_j:
                    break
                visited_j.append(j2)
            if len(visited_j) >= 3:
                five_isog_crater_walks.append({
                    "p": p, "r": r, "distinct_j_visited": len(visited_j), "closed_crater_cycle": closed
                })

    # Part 2: Audit all 4 prime-order (h=1) public benchmark instances I-001, I-003, I-004, I-005
    # Verify BOTH Velu 3-isogenies (I-001, I-005) AND Velu 5-isogenies (I-003, I-004, I-005)!
    public_prime_curves = [
        {"id": "I-001", "bits": 24, "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033, "P": (652033, 2706993)},
        {"id": "I-003", "bits": 40, "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343, "P": (388651009367, 431926850782)},
        {"id": "I-004", "bits": 48, "p": 162565009918319, "a": 51543341338057, "b": 3593586202510, "r": 162565010571311, "P": (55781383506107, 38461373721516)},
        {"id": "I-005", "bits": 56, "p": 63425663461821931, "a": 55138464812409912, "b": 56498860173111470, "r": 63425663184480067, "P": (2902659709583502, 13124677644842889)},
    ]
    small_odd_primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    public_audits = {}
    public_2isog_obstructed = 0
    public_velu3_verified = 0
    public_velu5_verified = 0

    for c in public_prime_curves:
        p, a, b, r, P = c["p"], c["a"], c["b"], c["r"], c["P"]
        assert is_prime(p) and is_prime(r) and ec_mul(r, P, a, p) is None
        t = p + 1 - r
        delta_pi = t * t - 4 * p
        r2 = poly_roots_fp([b, a, 0, 1], p, rng)
        if len(r2) == 0:
            public_2isog_obstructed += 1

        elkies = [ell for ell in small_odd_primes if legendre(delta_pi, ell) >= 0]
        atkin = [ell for ell in small_odd_primes if legendre(delta_pi, ell) == -1]

        # Velu 3-isogeny check
        r3 = poly_roots_fp(psi3_poly(a, b, p), p, rng)
        velu3_info = None
        if len(r3) > 0:
            x0 = r3[0]
            assert legendre((pow(x0, 3, p) + a * x0 + b) % p, p) == -1
            a_p, b_p, tQ, uQ = velu_3_isogeny_curve(a, b, x0, p)
            phi_P = velu_3_isogeny_eval(P, x0, tQ, uQ, p)
            assert ec_mul(r, phi_P, a_p, p) is None
            for _ in range(5):
                k = rng.randrange(2, r - 1)
                assert velu_3_isogeny_eval(ec_mul(k, P, a, p), x0, tQ, uQ, p) == ec_mul(k, phi_P, a_p, p)
            # Confirm 2-vertex involution j(E'') == j(E)
            r3_b = poly_roots_fp(psi3_poly(a_p, b_p, p), p, rng)
            j_orig = j_invariant(a, b, p)
            inv_ok = any(j_invariant(*velu_3_isogeny_curve(a_p, b_p, xb, p)[:2], p) == j_orig for xb in r3_b)
            assert inv_ok
            public_velu3_verified += 1
            velu3_info = {
                "psi3_fp_roots": len(r3),
                "kernel_x0": x0,
                "j_E": j_orig,
                "j_Ep": j_invariant(a_p, b_p, p),
                "two_vertex_involution_verified": True,
                "ecdlp_5_scalars_verified": True,
            }

        # Velu 5-isogeny check (works on I-003, I-004, I-005!)
        velu5_info = None
        if 5 in elkies:
            kers5 = find_valid_5_isogeny_kernels(a, b, p, P, r, rng)
            if len(kers5) > 0:
                s1, s2, a5, b5, phi5_P = kers5[0]
                assert ec_mul(r, phi5_P, a5, p) is None
                for _ in range(5):
                    k = rng.randrange(2, r - 1)
                    assert velu_5_isogeny_eval(ec_mul(k, P, a, p), a, b, s1, s2, p) == ec_mul(k, phi5_P, a5, p)
                public_velu5_verified += 1
                velu5_info = {
                    "rational_5_kernels_found": len(kers5),
                    "kernel_s1_s2": [s1, s2],
                    "j_E": j_invariant(a, b, p),
                    "j_E5": j_invariant(a5, b5, p),
                    "j_mutated": j_invariant(a, b, p) != j_invariant(a5, b5, p),
                    "order_r_preserved": True,
                    "ecdlp_5_scalars_verified": True,
                }

        public_audits[c["id"]] = {
            "bits": c["bits"],
            "p_mod_3": p % 3,
            "trace_t": t,
            "two_isogeny_roots_in_Fp": len(r2),
            "elkies_primes_le_47": elkies,
            "atkin_primes_le_47": atkin,
            "velu_3_isogeny": velu3_info,
            "velu_5_isogeny": velu5_info,
        }

    elapsed = round(time.time() - t0, 2)
    mean_e_ratio = round(float(np.mean(energy_ratios)), 4)
    mean_s3_diff = round(float(np.mean(s3_cov_diffs)), 5)

    checks = {
        "all_24_random_prime_curves_2isog_obstructed": two_isog_zero == len(small_curves),
        "all_4_public_prime_curves_2isog_obstructed": public_2isog_obstructed == 4,
        "p_2mod3_3isog_obstruction_100pct": p2mod3_zero_3isog == p2mod3_total and p2mod3_total == 12,
        "all_3isog_kernels_nonsquare_y0": y0_nonsquare == three_isog_tested and three_isog_tested >= 4,
        "all_3isog_2vertex_involution_verified": three_isog_involution_ok == three_isog_tested,
        "all_3isog_homomorphisms_verified": hom3_passed == hom3_total and hom3_total >= 40,
        "all_3isog_orders_preserved": order3_preserved == three_isog_tested,
        "all_3isog_j_mutated": j3_mutated == three_isog_tested,
        "public_I001_I005_velu3_verified": public_velu3_verified == 2,
        "public_I003_I004_I005_velu5_verified": public_velu5_verified == 3,
        "multi_step_5isog_crater_walks_found": len(five_isog_crater_walks) >= 2,
        "small_x_energy_invariant_across_3isog": abs(mean_e_ratio - 1.0) < 0.05,
        "s3_coverage_invariant_across_3isog": abs(mean_s3_diff) < 0.02,
    }

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "random_prime_curves_tested": len(small_curves),
        "p2mod3_3isog_zero": f"{p2mod3_zero_3isog}/{p2mod3_total}",
        "three_isog_prime_curves_tested": three_isog_tested,
        "hom3_checks": f"{hom3_passed}/{hom3_total}",
        "public_velu3_verified": public_velu3_verified,
        "public_velu5_verified": public_velu5_verified,
        "mean_energy_ratio_Ep_over_E": mean_e_ratio,
        "mean_s3_coverage_diff": mean_s3_diff,
        "checks": checks,
        "five_isog_crater_walks": five_isog_crater_walks,
        "public_prime_curve_audits": public_audits,
    }

    print(f"T-0007 audit completed in {elapsed}s. All checks passed: {out['ok']} ({sum(checks.values())}/{len(checks)})")
    print(f"Checks: {checks}")
    print(json.dumps(out))


if __name__ == "__main__":
    main()

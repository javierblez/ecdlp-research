#!/usr/bin/env python3
"""
Deterministic pure-Python verification for T-0104:
  G_6-Equivariant Multiplicative-Character & 2D GLV-Box Distinguishing
  Degree Barriers on Prime-Order j=0 CM Curves y^2 = x^3 + b over
  Pseudo-Mersenne Primes p = 2^k - c = 1 (mod 3).

Verifies:
  - Theorem 1: Exact sextic non-residuosity of b (chi_2(b)=-1, chi_3(b)!=1,
               r = 1 mod 6, x,y != 0) and exact p mod 9 cubic-character
               trichotomy (exact 0 orbit sum & mu_3-twisted DFT when 3 || p-1;
               G_6-invariance & exact 3-term Jacobi sum <= 3*sqrt(p) when 9 | p-1)
  - Theorem 2: Exact G_6-quotient t=x^3 Fourier invariance hat(a)(+-lambda^j*xi)=hat(a)(xi),
               exact 0 correlation with non-G_6-invariant predicates (LSB, MSB),
               and Weil-Prym shift-decorrelation bound sqrt((1 + 24*d_t*sqrt(p))/r)
  - Theorem 3: Eisenstein A_2 dual-lattice minimum L_inf separation >= 1/sqrt(3r),
               exact 2D GLV-box injectivity & O((ln r)^2) Wiener-norm bound, and
               k-probe Boolean Legendre distinguishing barrier on 2D GLV boxes
  - secp256k1 (k=256) exact algebraic audit: pseudo-Mersenne p = 2^256 - 2^32 - 977,
               p = 7 mod 9 (so chi_3(beta) != 1), chi_2(7)=-1, chi_3(7)!=1,
               r = 1 mod 6, and A_2 GLV basis norm check
  - Baseline calibration: Plain vs G_6-class Pollard rho with fruitless-cycle
               escape across pseudo-Mersenne j=0 curves (k = 16, 18, 20, 22),
               100% [n]P = Q verified

Zero external dependencies; deterministic seed; prints single-line JSON on stdout.
"""

import cmath
import json
import math
import random
import sys
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    # Deterministic Miller-Rabin for 64-bit + strong bases for larger n
    d = n - 1
    s = 0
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
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(val: int, p: int) -> int:
    v = val % p
    if v == 0:
        return 0
    return 1 if pow(v, (p - 1) // 2, p) == 1 else -1


def primitive_root(p: int) -> int:
    phi = p - 1
    factors = []
    tmp = phi
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in factors):
            return g
    raise RuntimeError(f"No primitive root for p={p}")


def build_dlog_table(p: int, g: int) -> dict:
    tbl = {}
    cur = 1
    for e in range(p - 1):
        tbl[cur] = e
        cur = (cur * g) % p
    return tbl


def mult_char_factory(p: int, m: int, dlog_tbl: dict):
    assert (p - 1) % m == 0
    roots = [cmath.exp(2j * math.pi * k / m) for k in range(m)]

    def chi(val):
        if val is None:
            return 0j
        v = val % p
        if v == 0:
            return 0j
        return roots[dlog_tbl[v] % m]

    return chi


def ec_add_j0(P, Q, p: int):
    """Exact affine addition on E_b/F_p : y^2 = x^3 + b (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_j0(k: int, P, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_j0(R, Q, p)
        Q = ec_add_j0(Q, Q, p)
        k >>= 1
    return R


def enumerate_j0_curve(p: int, b: int):
    sq_roots = {}
    for y in range(p):
        sq_roots.setdefault((y * y) % p, []).append(y)
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs in sq_roots:
            for y in sq_roots[rhs]:
                pts.append((x, y))
    return pts


def cornacchia_j0_orders(p: int):
    """
    For prime p = 1 (mod 3), solve 4*p = u^2 + 3*v^2 via Cornacchia's algorithm
    and return the 6 possible curve orders #E_b(F_p) = p + 1 - t for j = 0 twists.
    """
    assert p % 3 == 1
    # Find square root of -3 mod p
    # Since p = 1 mod 3, any primitive cube root beta gives sqrt(-3) = 2*beta + 1
    beta = None
    for g in range(2, p):
        cand = pow(g, (p - 1) // 3, p)
        if cand != 1:
            beta = cand
            break
    r0 = (2 * beta + 1) % p
    assert (r0 * r0 + 3) % p == 0
    if r0 % 2 == 0:
        r0 = p - r0
    # Cornacchia on 4*p = u^2 + 3*v^2: start with (2p, r0)
    a_val, b_val = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b_val > limit:
        a_val, b_val = b_val, a_val % b_val
    u = b_val
    rem = 4 * p - u * u
    assert rem % 3 == 0
    v = math.isqrt(rem // 3)
    assert u * u + 3 * v * v == 4 * p
    # The 6 possible traces are +-u, +-(u+3v)/2, +-(u-3v)/2
    traces = {u, -u, (u + 3 * v) // 2, -(u + 3 * v) // 2, (u - 3 * v) // 2, -(u - 3 * v) // 2}
    return sorted(p + 1 - t for t in traces), beta


def find_prime_order_j0_pm(k_bits: int, mod9_filter=None):
    """
    Deterministically find a pseudo-Mersenne prime p = 2^k - c = 1 (mod 3)
    (smallest odd c > 0) and smallest b >= 1 such that E_b : y^2 = x^3 + b
    has prime order r = #E_b(F_p) (cofactor h = 1) and r != p.
    """
    base = 1 << k_bits
    for c in range(1, min(base - 5, 20000), 2):
        p = base - c
        if p < 19 or p % 3 != 1:
            continue
        if mod9_filter is not None and (p % 9) not in mod9_filter:
            continue
        if not is_prime(p):
            continue
        orders, beta = cornacchia_j0_orders(p)
        prime_orders = [r for r in orders if r != p and is_prime(r)]
        if not prime_orders:
            continue
        # Find smallest b >= 1 whose curve has one of the prime orders
        for b in range(1, p):
            # Necessary condition: b neither square nor cube
            if pow(b, (p - 1) // 2, p) == 1 or pow(b, (p - 1) // 3, p) == 1:
                continue
            # Find a point P on y^2 = x^3 + b
            pt = None
            for x in range(1, p):
                rhs = (pow(x, 3, p) + b) % p
                if pow(rhs, (p - 1) // 2, p) == 1:
                    # Compute sqrt(rhs) mod p (Tonelli-Shanks)
                    y = sqrt_mod_p(rhs, p)
                    pt = (x, y)
                    break
            if pt is None:
                continue
            for r in prime_orders:
                if ec_mul_j0(r, pt, p) is None:
                    # Verify order is exact prime r and find lambda for phi(P) = [lambda]P
                    phi_P = ((beta * pt[0]) % p, pt[1])
                    # Solve lam^2 + lam + 1 = 0 mod r
                    lam = find_cube_root_mod_r(r, pt, phi_P, p)
                    return p, c, b, r, beta, lam, pt
    raise RuntimeError(f"No pseudo-Mersenne j=0 prime-order curve found for k={k_bits}")


def sqrt_mod_p(n: int, p: int) -> int:
    n %= p
    if n == 0:
        return 0
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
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
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def find_cube_root_mod_r(r: int, P, phi_P, p: int) -> int:
    """Find exact eigenvalue lambda mod r satisfying phi(P) = [lambda]P."""
    assert r % 3 == 1
    lam1 = None
    for g in range(2, r):
        cand = pow(g, (r - 1) // 3, r)
        if cand != 1:
            lam1 = cand
            break
    lam2 = (r - 1 - lam1) % r
    if ec_mul_j0(lam1, P, p) == phi_P:
        return lam1
    assert ec_mul_j0(lam2, P, p) == phi_P
    return lam2


def dft_magnitudes(seq):
    r = len(seq)
    w_base = [cmath.exp(2j * math.pi * k / r) for k in range(r)]
    out = []
    for xi in range(r):
        s = 0j
        idx = 0
        for val in seq:
            if val != 0:
                s += val * w_base[idx]
            idx += xi
            if idx >= r:
                idx -= r
        out.append(abs(s))
    return out


def dft_complex(seq):
    r = len(seq)
    w_base = [cmath.exp(2j * math.pi * k / r) for k in range(r)]
    out = []
    for xi in range(r):
        s = 0j
        idx = 0
        for val in seq:
            if val != 0:
                s += val * w_base[idx]
            idx += xi
            if idx >= r:
                idx -= r
        out.append(s)
    return out


def jacobi_sum(chi1, chi2, p: int) -> complex:
    s = 0j
    for u in range(1, p):
        s += chi1(u) * chi2((1 - u) % p)
    return s


def canonical_g6_rep(pt, beta: int, beta2: int, p: int):
    """Canonical G_6 = <-1, phi> orbit representative: smallest x among {x, beta*x, beta^2*x}, y <= p//2."""
    x, y = pt
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    # Choose smallest x and track which power of phi and sign of y was applied
    if x <= x1 and x <= x2:
        xc, j = x, 0
    elif x1 <= x and x1 <= x2:
        xc, j = x1, 1
    else:
        xc, j = x2, 2
    if y <= p // 2:
        return (xc, y), 1, j
    else:
        return (xc, p - y), -1, j


def pollard_rho_plain(P, Q, r: int, p: int, rng: random.Random, branches: int = 32):
    """Plain r-adding walk Pollard rho with Floyd/Brent cycle detection via table."""
    # Precompute branch steps M_i = [u_i]P + [v_i]Q
    u_tab = [rng.randrange(1, r) for _ in range(branches)]
    v_tab = [rng.randrange(1, r) for _ in range(branches)]
    M_tab = [ec_add_j0(ec_mul_j0(u_tab[i], P, p), ec_mul_j0(v_tab[i], Q, p), p) for i in range(branches)]
    ops = 0

    for _restart in range(20):
        a_cur = rng.randrange(1, r)
        b_cur = rng.randrange(1, r)
        X = ec_add_j0(ec_mul_j0(a_cur, P, p), ec_mul_j0(b_cur, Q, p), p)
        seen = {}
        while True:
            if X is None:
                break
            key = X
            if key in seen:
                a0, b0 = seen[key]
                db = (b_cur - b0) % r
                if db != 0:
                    da = (a0 - a_cur) % r
                    k_sol = (da * pow(db, -1, r)) % r
                    return k_sol, ops
                break
            seen[key] = (a_cur, b_cur)
            idx = X[0] % branches
            X = ec_add_j0(X, M_tab[idx], p)
            a_cur = (a_cur + u_tab[idx]) % r
            b_cur = (b_cur + v_tab[idx]) % r
            ops += 1
    raise RuntimeError("Plain rho failed to converge")


def pollard_rho_g6(P, Q, r: int, p: int, beta: int, lam: int, rng: random.Random, branches: int = 32):
    """
    Order-6 automorphism equivalence-class Pollard rho on G_6 = <-1, phi> with
    fruitless-cycle escape (counted doubling escape on short orbit-repeat).
    """
    beta2 = (beta * beta) % p
    lam_pows = [1, lam, (lam * lam) % r]
    u_tab = [rng.randrange(1, r) for _ in range(branches)]
    v_tab = [rng.randrange(1, r) for _ in range(branches)]
    M_tab = [ec_add_j0(ec_mul_j0(u_tab[i], P, p), ec_mul_j0(v_tab[i], Q, p), p) for i in range(branches)]
    ops = 0
    escapes = 0

    for _restart in range(30):
        a_cur = rng.randrange(1, r)
        b_cur = rng.randrange(1, r)
        X = ec_add_j0(ec_mul_j0(a_cur, P, p), ec_mul_j0(b_cur, Q, p), p)
        seen = {}
        while True:
            if X is None:
                break
            X_can, sgn, j = canonical_g6_rep(X, beta, beta2, p)
            # X_can = [sgn * lam^j] X
            mult = (sgn * lam_pows[j]) % r
            a_can = (a_cur * mult) % r
            b_can = (b_cur * mult) % r
            if X_can in seen:
                a0, b0 = seen[X_can]
                db = (b_can - b0) % r
                if db != 0:
                    da = (a0 - a_can) % r
                    k_sol = (da * pow(db, -1, r)) % r
                    return k_sol, ops, escapes
                # Fruitless cycle detected: counted doubling escape
                X = ec_add_j0(X_can, X_can, p)
                a_cur = (2 * a_can) % r
                b_cur = (2 * b_can) % r
                ops += 1
                escapes += 1
                continue
            seen[X_can] = (a_can, b_can)
            idx = X_can[0] % branches
            X = ec_add_j0(X_can, M_tab[idx], p)
            a_cur = (a_can + u_tab[idx]) % r
            b_cur = (b_can + v_tab[idx]) % r
            ops += 1
    raise RuntimeError("G_6 rho failed to converge")


def secp256k1_audit():
    """Exact algebraic verification of Theorem 1 & A_2 rigidity on secp256k1 (k=256)."""
    p = (1 << 256) - (1 << 32) - 977
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    b = 7
    beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8

    checks = {
        "p_mod_9": p % 9,
        "p_is_prime": is_prime(p),
        "r_is_prime": is_prime(r),
        "r_mod_6": r % 6,
        "G_on_curve": (Gy * Gy - (pow(Gx, 3, p) + b)) % p == 0,
        "beta_order_3": beta != 1 and pow(beta, 3, p) == 1,
        "lam_order_3": lam != 1 and (lam * lam + lam + 1) % r == 0,
        "chi2_b_is_minus1": pow(b, (p - 1) // 2, p) == p - 1,
        "chi3_b_nontrivial": pow(b, (p - 1) // 3, p) != 1,
        "chi3_beta_nontrivial": pow(beta, (p - 1) // 3, p) != 1,  # because p = 7 mod 9!
        "phi_G_equals_lam_G": ec_mul_j0(lam, (Gx, Gy), p) == ((beta * Gx) % p, Gy),
    }
    # Verify exact GLV short vector (u, v) in Lambda has Eisenstein norm u^2 - u*v + v^2 == r
    # Standard secp256k1 GLV shortest vector from Cornacchia:
    # Compute via extended Euclidean algorithm on (r, lam) stopping when rem < sqrt(r)
    a0, b0 = r, lam
    t0, t1 = 0, 1
    lim = math.isqrt(r)
    while b0 > lim:
        q = a0 // b0
        a0, b0 = b0, a0 - q * b0
        t0, t1 = t1, t0 - q * t1
    u_short, v_short = b0, -t1
    assert (u_short + lam * v_short) % r == 0
    eis_norm = u_short * u_short - u_short * v_short + v_short * v_short
    checks["glv_shortest_eis_norm_eq_r"] = (eis_norm == r)
    checks["all_ok"] = all(
        checks[k]
        for k in (
            "p_is_prime",
            "r_is_prime",
            "G_on_curve",
            "beta_order_3",
            "lam_order_3",
            "chi2_b_is_minus1",
            "chi3_b_nontrivial",
            "chi3_beta_nontrivial",
            "phi_G_equals_lam_G",
            "glv_shortest_eis_norm_eq_r",
        )
    ) and checks["p_mod_9"] == 7 and checks["r_mod_6"] == 1
    return checks


def main():
    t0 = time.perf_counter()

    # Build exhaustive pseudo-Mersenne j=0 suite for k = 7, 8, 9, 10
    # Include BOTH p = 4, 7 mod 9 (3 || p-1) and p = 1 mod 9 (9 | p-1)
    small_suite = [
        ("pm_k7_mod9_47", *find_prime_order_j0_pm(7, mod9_filter={4, 7})),
        ("pm_k7_mod9_1", *find_prime_order_j0_pm(7, mod9_filter={1})),
        ("pm_k8_mod9_47", *find_prime_order_j0_pm(8, mod9_filter={4, 7})),
        ("pm_k8_mod9_1", *find_prime_order_j0_pm(8, mod9_filter={1})),
        ("pm_k9_mod9_47", *find_prime_order_j0_pm(9, mod9_filter={4, 7})),
        ("pm_k9_mod9_1", *find_prime_order_j0_pm(9, mod9_filter={1})),
        ("pm_k10_mod9_47", *find_prime_order_j0_pm(10, mod9_filter={4, 7})),
    ]

    thm1_checks = 0
    thm1_violations = 0
    thm2_inv_checks = 0
    thm2_inv_violations = 0
    thm2_fourier_checks = 0
    thm2_fourier_violations = 0
    thm2_max_ratio = 0.0
    thm3_sep_checks = 0
    thm3_sep_violations = 0
    thm3_wiener_checks = 0
    thm3_wiener_violations = 0
    thm3_glv_corr_checks = 0
    thm3_glv_corr_violations = 0
    thm3_glv_max_ratio = 0.0

    print("=== T-0104: j=0 CM Character & 2D GLV-Box Barrier Verification ===", file=sys.stderr)
    glv_rows = []
    jacobi_rows = []

    for label, p, c, b, r, beta, lam, P in small_suite:
        # Build exact point list [n]P
        sub = [None] * r
        cur = None
        for n in range(r):
            sub[n] = cur
            cur = ec_add_j0(cur, P, p)
        assert cur is None and len(set(sub)) == r

        g = primitive_root(p)
        dlog_tbl = build_dlog_table(p, g)
        chi2 = mult_char_factory(p, 2, dlog_tbl)
        chi3 = mult_char_factory(p, 3, dlog_tbl)

        # --- Theorem 1: Sextic non-residuosity & p mod 9 cubic-character trichotomy ---
        thm1_checks += 1
        sextic_ok = (
            legendre(b, p) == -1
            and abs(chi3(b) - 1.0) > 1e-6
            and r % 6 == 1
            and all(pt[0] != 0 and pt[1] != 0 for pt in sub[1:])
        )
        if not sextic_ok:
            thm1_violations += 1

        chi3_seq = [0j] + [chi3(pt[0]) for pt in sub[1:]]
        sum_chi3 = sum(chi3_seq)
        dft_chi3 = dft_complex(chi3_seq)
        chi3_beta = chi3(beta)

        if p % 9 in (4, 7):
            # Case 3 || p-1: chi_3(beta) != 1, sum == 0, hat(lam*xi) == chi3(beta)^(-1) * hat(xi)
            thm1_checks += 1
            twist_err = max(
                abs(dft_chi3[(lam * xi) % r] - chi3_beta.conjugate() * dft_chi3[xi])
                for xi in range(r)
            )
            ok_case1 = abs(chi3_beta - 1.0) > 1e-6 and abs(sum_chi3) < 1e-9 and twist_err < 1e-7
            if not ok_case1:
                thm1_violations += 1
        else:
            # Case 9 | p-1: chi_3(beta) == 1, chi_3(x) = chi_9(t), exact 3-term Jacobi sum
            chi9 = mult_char_factory(p, 9, dlog_tbl)
            # Ensure chi9^3 == chi3 (already true by same primitive root g!)
            thm1_checks += 1
            g6_const = all(
                abs(chi3(sub[n][0]) - chi9(pow(sub[n][0], 3, p))) < 1e-9
                and abs(chi3(sub[n][0]) - chi3(sub[(lam * n) % r][0])) < 1e-9
                for n in range(1, r)
            )
            # Closed-form 3-term Jacobi sum: S = -sum_{j=0}^2 chi9^(1+3j)(b) * J(chi9^(1+3j), chi2)
            jac_formula = 0j
            for j in range(3):
                exp_j = 1 + 3 * j
                psi_j = lambda u, e=exp_j: chi9(u) ** e
                jac_formula += (chi9(b) ** exp_j) * jacobi_sum(psi_j, chi2, p)
            jac_formula = -jac_formula
            err_jac = abs(sum_chi3 - jac_formula)
            ok_case2 = (
                abs(chi3_beta - 1.0) < 1e-9
                and g6_const
                and err_jac < 1e-7
                and abs(sum_chi3) <= 3.0 * math.sqrt(p) + 1e-9
            )
            if not ok_case2:
                thm1_violations += 1
            jacobi_rows.append(
                {
                    "p": p,
                    "c": c,
                    "b": b,
                    "r": r,
                    "abs_sum": round(abs(sum_chi3), 4),
                    "3_sqrt_p": round(3.0 * math.sqrt(p), 4),
                    "formula_err": f"{err_jac:.2e}",
                }
            )

        # --- Theorem 2: G_6-quotient t = x^3 Fourier invariance & Weil-Prym bound ---
        t_vals = [None] + [pow(pt[0], 3, p) for pt in sub[1:]]
        # Predicates: LSB and MSB (both have zero G_6-orbit average since -1 flips them!)
        pi_lsb = [0] + [1 if n % 2 == 0 else -1 for n in range(1, r)]
        half = (r - 1) // 2
        pi_msb = [0] + [1 if n <= half else -1 for n in range(1, r)]

        t_funcs = [
            ("t+1", 1, lambda t: None if t is None else (t + 1) % p),
            ("t-3", 1, lambda t: None if t is None else (t - 3) % p),
            ("(t+1)/(t+2)", 1, lambda t: None if (t is None or (t + 2) % p == 0) else ((t + 1) * pow((t + 2) % p, -1, p)) % p),
            ("t^2+2t+5", 2, lambda t: None if t is None else (t * t + 2 * t + 5) % p),
            ("t^3+t+7", 3, lambda t: None if t is None else (t * t * t + t + 7) % p),
        ]

        char_orders = [2, 3]
        if (p - 1) % 6 == 0:
            char_orders.append(6)

        for m in char_orders:
            if math.gcd(m, r) != 1:
                continue
            chi_m = mult_char_factory(p, m, dlog_tbl)
            for fname, d_t, fn_t in t_funcs:
                if 12 * d_t >= r:
                    continue
                seq = [chi_m(fn_t(t_vals[n])) for n in range(r)]
                # Exact G_6 DFT invariance: hat(a)(+-lam^j * xi) == hat(a)(xi)
                dft_s = dft_complex(seq)
                inv_err = 0.0
                for xi in range(1, r):
                    base_v = dft_s[xi]
                    for sgn in (1, -1):
                        for lp in (1, lam, (lam * lam) % r):
                            idx_orb = (sgn * lp * xi) % r
                            e = abs(dft_s[idx_orb] - base_v)
                            if e > inv_err:
                                inv_err = e
                # Exact 0 correlation with LSB & MSB
                c_lsb = abs(sum(pi_lsb[n] * seq[n] for n in range(1, r)))
                c_msb = abs(sum(pi_msb[n] * seq[n] for n in range(1, r)))
                thm2_inv_checks += 1
                if inv_err > 1e-7 or c_lsb > 1e-8 or c_msb > 1e-8:
                    thm2_inv_violations += 1

                # Uniform Fourier bound: sqrt((1 + 24*d_t*sqrt(p))/r)
                max_f = max(abs(dft_s[xi]) for xi in range(1, r)) / r
                bound_f = math.sqrt((1.0 + 24.0 * d_t * math.sqrt(p)) / r)
                thm2_fourier_checks += 1
                ratio = max_f / bound_f
                if ratio > thm2_max_ratio:
                    thm2_max_ratio = ratio
                if max_f > bound_f + 1e-9:
                    thm2_fourier_violations += 1

        # --- Theorem 3: A_2 dual-lattice separation & 2D GLV-box Wiener norm + Boolean barrier ---
        # 1. Exact minimum L_inf separation of v_xi = (xi/r, xi*lam/r) mod Z^2 over ALL nonzero xi
        min_linf = 1.0
        for xi in range(1, r):
            a_c = xi if xi <= r // 2 else xi - r
            b_raw = (xi * lam) % r
            b_c = b_raw if b_raw <= r // 2 else b_raw - r
            dist = max(abs(a_c), abs(b_c)) / r
            if dist < min_linf:
                min_linf = dist
        sep_lb = 1.0 / math.sqrt(3.0 * r)
        thm3_sep_checks += 1
        if min_linf < sep_lb - 1e-12:
            thm3_sep_violations += 1

        # 2. Macroscopic 2D GLV box B_{L,L} with L = floor(sqrt(r/13)) (guaranteed injective!)
        L = max(1, math.isqrt(r // 13))
        box_elems = set()
        for u in range(-L, L + 1):
            for v in range(-L, L + 1):
                box_elems.add((u + v * lam) % r)
        expected_box_size = (2 * L + 1) ** 2
        assert len(box_elems) == expected_box_size, "GLV box collision!"

        pi_glv = [1.0 if n in box_elems else 0.0 for n in range(r)]
        mu_glv = expected_box_size / r
        pi_glv_centered = [val - mu_glv for val in pi_glv]
        mags_glv = dft_magnitudes(pi_glv)
        wiener_exact = sum(mags_glv) / r
        wiener_centered = sum(mags_glv[1:]) / r
        J_grid = math.ceil(math.sqrt(3.0 * r) / 2.0)
        H_J = sum(1.0 / j for j in range(1, J_grid + 1))
        wiener_bound = ((2 * L + 1) / math.sqrt(r) + 2.0 * math.sqrt(3.0) * H_J) ** 2
        thm3_wiener_checks += 1
        if wiener_exact > wiener_bound + 1e-9:
            thm3_wiener_violations += 1

        # 3. Single-probe and k=2 Boolean optimal truth-table distinguishing test on 2D GLV box!
        # Use t-functions F_1(t) = t+1 (d_t=1), F_2(t) = t-3 (d_t=1)
        leg_f1 = [0 if t_vals[n] is None else legendre((t_vals[n] + 1) % p, p) for n in range(r)]
        leg_f2 = [0 if t_vals[n] is None else legendre((t_vals[n] - 3) % p, p) for n in range(r)]
        # Optimal k=2 Boolean truth table B* for centered GLV box
        cell_sums = {}
        for n in range(1, r):
            v = (leg_f1[n], leg_f2[n])
            if 0 in v:
                continue
            cell_sums[v] = cell_sums.get(v, 0.0) + pi_glv_centered[n]
        opt_tbl = {cell: (1 if s >= 0 else -1) for cell, s in cell_sums.items()}
        b_opt_seq = [opt_tbl.get((leg_f1[n], leg_f2[n]), 0) for n in range(r)]
        corr_glv_opt = abs(sum(pi_glv_centered[n] * b_opt_seq[n] for n in range(r))) / r

        # Proved Theorem 3(b)-(c) bound for k=2, D = 6*d_t = 6 (so k*D = 12 < r/2 for r >= 25)
        k_b = 2
        D_b = 6
        assert 2 * k_b * D_b < r
        fourier_b = (
            math.sqrt(2**k_b - 1) * math.sqrt((1.0 + 4.0 * k_b * D_b * math.sqrt(p)) / r)
            + ((2 ** (k_b / 2.0) + 1.0) * (2 * k_b * D_b + 1)) / r
        )
        glv_corr_bound = wiener_centered * fourier_b
        thm3_glv_corr_checks += 1
        ratio_g = corr_glv_opt / glv_corr_bound
        if ratio_g > thm3_glv_max_ratio:
            thm3_glv_max_ratio = ratio_g
        if corr_glv_opt > glv_corr_bound + 1e-9:
            thm3_glv_corr_violations += 1

        glv_rows.append(
            {
                "label": label,
                "p": p,
                "c": c,
                "b": b,
                "r": r,
                "min_linf": round(min_linf, 5),
                "lb_1_sqrt3r": round(sep_lb, 5),
                "L": L,
                "box_frac": round(mu_glv, 3),
                "wiener_exact": round(wiener_exact, 3),
                "wiener_bound": round(wiener_bound, 2),
                "opt_k2_corr": round(corr_glv_opt, 5),
            }
        )

    # --- secp256k1 (k=256) algebraic audit ---
    secp = secp256k1_audit()

    # --- Baseline calibration: Plain vs G_6-class Pollard rho across k = 16, 18, 20, 22 ---
    rng = random.Random(20261211)
    rho_rows = []
    rho_solves_total = 0
    rho_solves_verified = 0
    for k_bits, trials in [(16, 20), (18, 20), (20, 15), (22, 10)]:
        p, c, b, r, beta, lam, P = find_prime_order_j0_pm(k_bits)
        plain_ops_list = []
        g6_ops_list = []
        g6_escapes = 0
        for _ in range(trials):
            secret = rng.randrange(2, r - 1)
            Q = ec_mul_j0(secret, P, p)
            k_p, ops_p = pollard_rho_plain(P, Q, r, p, rng)
            k_g, ops_g, esc_g = pollard_rho_g6(P, Q, r, p, beta, lam, rng)
            rho_solves_total += 2
            if k_p == secret and ec_mul_j0(k_p, P, p) == Q:
                rho_solves_verified += 1
            if k_g == secret and ec_mul_j0(k_g, P, p) == Q:
                rho_solves_verified += 1
            plain_ops_list.append(ops_p)
            g6_ops_list.append(ops_g)
            g6_escapes += esc_g
        mean_p = sum(plain_ops_list) / trials
        mean_g = sum(g6_ops_list) / trials
        sqrt_r = math.sqrt(r)
        rho_rows.append(
            {
                "k": k_bits,
                "p": p,
                "c": c,
                "b": b,
                "r": r,
                "trials": trials,
                "plain_mean_ops": round(mean_p, 1),
                "plain_over_sqrtr": round(mean_p / sqrt_r, 3),
                "g6_mean_ops": round(mean_g, 1),
                "g6_over_sqrtr": round(mean_g / sqrt_r, 3),
                "speedup": round(mean_p / mean_g, 3),
                "g6_escapes": g6_escapes,
            }
        )

    # Fit OLS log-log slopes across k = 16..22
    xs = [math.log(row["r"]) for row in rho_rows]
    ys_p = [math.log(row["plain_mean_ops"]) for row in rho_rows]
    ys_g = [math.log(row["g6_mean_ops"]) for row in rho_rows]
    xm = sum(xs) / len(xs)
    slope_plain = sum((x - xm) * (y - sum(ys_p) / len(ys_p)) for x, y in zip(xs, ys_p)) / sum((x - xm) ** 2 for x in xs)
    slope_g6 = sum((x - xm) * (y - sum(ys_g) / len(ys_g)) for x, y in zip(xs, ys_g)) / sum((x - xm) ** 2 for x in xs)
    pooled_speedup = sum(row["plain_over_sqrtr"] for row in rho_rows) / sum(row["g6_over_sqrtr"] for row in rho_rows)

    elapsed = time.perf_counter() - t0

    print("\n--- Theorem 1: p = 1 (mod 9) Exact 3-Term Jacobi Sum Verification ---", file=sys.stderr)
    for row in jacobi_rows:
        print(f"  p={row['p']:4d} (2^k-{row['c']:2d}) b={row['b']:2d} r={row['r']:4d} |sum|={row['abs_sum']:7.4f} <= 3*sqrt(p)={row['3_sqrt_p']:7.4f} err={row['formula_err']}", file=sys.stderr)

    print("\n--- Theorem 3: A_2 Dual-Lattice Separation & 2D GLV-Box Wiener Norm ---", file=sys.stderr)
    for row in glv_rows:
        print(
            f"  {row['label']:15s} p={row['p']:4d} r={row['r']:4d} sep={row['min_linf']:.5f}>={row['lb_1_sqrt3r']:.5f} "
            f"L={row['L']:2d} ({row['box_frac']:.3f}r) W={row['wiener_exact']:6.3f}<={row['wiener_bound']:7.2f} opt_k2={row['opt_k2_corr']:.5f}",
            file=sys.stderr,
        )

    print("\n--- secp256k1 (k=256) Algebraic Audit ---", file=sys.stderr)
    print(f"  p mod 9 = {secp['p_mod_9']}, r mod 6 = {secp['r_mod_6']}, chi3(beta)!=1: {secp['chi3_beta_nontrivial']}, GLV Eis norm == r: {secp['glv_shortest_eis_norm_eq_r']}, all_ok: {secp['all_ok']}", file=sys.stderr)

    print("\n--- Calibrated Plain vs G_6-Class Pollard Rho (pseudo-Mersenne j=0, k=16..22) ---", file=sys.stderr)
    for row in rho_rows:
        print(
            f"  k={row['k']:2d} p=2^{row['k']}-{row['c']:<3d} b={row['b']:<2d} r={row['r']:<7d} "
            f"plain={row['plain_mean_ops']:6.1f} ({row['plain_over_sqrtr']:.3f}*sqrt(r)) "
            f"g6={row['g6_mean_ops']:6.1f} ({row['g6_over_sqrtr']:.3f}*sqrt(r)) "
            f"speedup={row['speedup']:.3f}x esc={row['g6_escapes']}",
            file=sys.stderr,
        )
    print(f"  OLS slopes: plain={slope_plain:.3f}, g6={slope_g6:.3f} | pooled speedup={pooled_speedup:.3f}x (ideal sqrt(6)=2.449x)", file=sys.stderr)

    total_violations = (
        thm1_violations
        + thm2_inv_violations
        + thm2_fourier_violations
        + thm3_sep_violations
        + thm3_wiener_violations
        + thm3_glv_corr_violations
        + (0 if secp["all_ok"] else 1)
        + (rho_solves_total - rho_solves_verified)
    )
    ok = total_violations == 0

    summary = {
        "ok": ok,
        "small_pm_curves_tested": len(small_suite),
        "thm1_checks": thm1_checks,
        "thm1_violations": thm1_violations,
        "thm2_inv_checks": thm2_inv_checks,
        "thm2_inv_violations": thm2_inv_violations,
        "thm2_fourier_checks": thm2_fourier_checks,
        "thm2_fourier_violations": thm2_fourier_violations,
        "thm2_max_bound_ratio": round(thm2_max_ratio, 4),
        "thm3_sep_checks": thm3_sep_checks,
        "thm3_sep_violations": thm3_sep_violations,
        "thm3_wiener_checks": thm3_wiener_checks,
        "thm3_wiener_violations": thm3_wiener_violations,
        "thm3_glv_corr_checks": thm3_glv_corr_checks,
        "thm3_glv_corr_violations": thm3_glv_corr_violations,
        "thm3_glv_max_ratio": round(thm3_glv_max_ratio, 4),
        "secp256k1_audit_ok": secp["all_ok"],
        "rho_solves_total": rho_solves_total,
        "rho_solves_verified": rho_solves_verified,
        "rho_slope_plain": round(slope_plain, 3),
        "rho_slope_g6": round(slope_g6, 3),
        "rho_pooled_speedup": round(pooled_speedup, 3),
        "total_violations": total_violations,
        "elapsed_sec": round(elapsed, 3),
    }
    print(json.dumps(summary, sort_keys=True))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Deterministic verification and calibration suite for T-0104:
  E / F_p : y^2 = x^3 + b  (a = 0, p = 2^k - c = 1 mod 3, prime order r = #E(F_p), r != p)
with the order-3 endomorphism phi(x, y) = (beta * x, y), phi^2 + phi + 1 = 0.

Verifies:
  1. Theorem 1: Exact mu_3-eigencharacters and 3-sparsity of division polynomials
     psi_m, phi_m, omega_m and the degree-m^2 mu_6-quotient map R_m(t) on t = x^3
     for m = 1..12 across pseudo-Mersenne j=0 curves (k = 10..26) and secp256k1 (k = 256).
  2. Theorem 2: Exact [-1]-even collapse A(x) = r/2, exact mu_3-orbit scalar sum
     dichotomy in {r, 2r}, exact shift-difference degree bound on full and partial
     subsets S, and exact sharp minimal rational interpolation degree d_rat(B_0) = floor(|U|/2)
     via F_p linear algebra across pseudo-Mersenne j=0 curves (k = 5..9).
  3. Theorem 3: Sparse pseudo-Mersenne reduction correctness and calibrated plain vs
     order-6 G_6-class distinguished-point Pollard rho across k = 16, 20, 24, 28
     with 100% [n]P = Q verification and fruitless-cycle accounting.
"""

import json
import math
import random
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Basic arithmetic, primality, and Cornacchia point counting for j = 0 curves
# ---------------------------------------------------------------------------

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic bases for all 64-bit integers; strong probable-prime above.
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


def mod_inv(a: int, p: int) -> int:
    return pow(a % p, p - 2, p)


def tonelli_shanks(n: int, p: int) -> Optional[int]:
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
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
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def primitive_cube_root_mod_p(p: int) -> int:
    assert p % 3 == 1
    exp = (p - 1) // 3
    for g in range(2, p):
        beta = pow(g, exp, p)
        if beta != 1:
            assert (beta * beta + beta + 1) % p == 0
            return beta
    raise RuntimeError("No cube root of unity found")


def cornacchia_4p(p: int) -> Tuple[int, int]:
    """Return positive integers (A, B) with 4*p = A^2 + 3*B^2 for prime p = 1 mod 3."""
    r0 = tonelli_shanks(-3, p)
    assert r0 is not None
    if r0 % 2 == 0:
        r0 = p - r0
    # Now r0^2 = -3 (mod 4p) is odd, so r0^2 = -3 mod 4*p? Check:
    # r0^2 + 3 = 0 mod p and r0 odd => r0^2 + 3 = 0 mod 4 => 4p | (r0^2 + 3).
    a, b = 2 * p, r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    c2 = rem // 3
    c = math.isqrt(c2)
    assert c * c == c2
    return b, c


def j0_candidate_orders(p: int) -> List[int]:
    """The six sextic-twist orders of y^2 = x^3 + b over F_p (p = 1 mod 3)."""
    A, B = cornacchia_4p(p)
    traces = [
        A,
        -A,
        (A + 3 * B) // 2,
        -(A + 3 * B) // 2,
        (A - 3 * B) // 2,
        -(A - 3 * B) // 2,
    ]
    return [p + 1 - t for t in traces]


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic on y^2 = x^3 + b (a = 0)
# ---------------------------------------------------------------------------

Point = Optional[Tuple[int, int]]


def ec_add(P: Point, Q: Point, p: int) -> Point:
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * mod_inv(2 * y1, p)) % p
    else:
        lam = ((y2 - y1) * mod_inv(x2 - x1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P: Point, p: int) -> Point:
    if k < 0:
        assert P is not None
        return ec_mul(-k, (P[0], (-P[1]) % p), p)
    R: Point = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def find_point(p: int, b: int) -> Tuple[int, int]:
    for x in range(1, p):
        rhs = (pow(x, 3, p) + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    raise RuntimeError("No affine point found")


def find_curve_order_j0(p: int, b: int) -> Tuple[int, Tuple[int, int]]:
    """Determine the exact group order of y^2 = x^3 + b among the 6 Cornacchia candidates."""
    cands = j0_candidate_orders(p)
    P = find_point(p, b)
    matching = [ord_c for ord_c in cands if ec_mul(ord_c, P, p) is None]
    if len(matching) == 1:
        return matching[0], P
    # Disambiguate with a few extra points if needed
    for x in range(2, min(p, 500)):
        rhs = (pow(x, 3, p) + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            Q = (x, y)
            matching = [ord_c for ord_c in matching if ec_mul(ord_c, Q, p) is None]
            if len(matching) == 1:
                return matching[0], Q
    raise RuntimeError(f"Could not uniquely determine order for p={p}, b={b}")


def generate_pseudo_mersenne_j0_curve(k: int) -> Dict:
    """
    Deterministically find the smallest odd c >= 1 such that p = 2^k - c is prime,
    p = 1 (mod 3), and there exists b >= 1 with E: y^2 = x^3 + b of prime order r > 3, r != p.
    """
    base = 1 << k
    c = 1
    while c < base // 2:
        p = base - c
        if p % 3 == 1 and p >= 7 and is_probable_prime(p):
            cands = j0_candidate_orders(p)
            prime_orders = [r for r in cands if r > 3 and r != p and is_probable_prime(r)]
            if prime_orders:
                for b in range(1, min(p, 200)):
                    r, P = find_curve_order_j0(p, b)
                    if r > 3 and r != p and is_probable_prime(r):
                        beta = primitive_cube_root_mod_p(p)
                        # Verify phi(P) = [lambda]P
                        phiP = ((beta * P[0]) % p, P[1])
                        lam = primitive_cube_root_mod_p(r)
                        if ec_mul(lam, P, p) != phiP:
                            lam = (lam * lam) % r
                        assert ec_mul(lam, P, p) == phiP
                        assert (lam * lam + lam + 1) % r == 0
                        return {
                            "k": k,
                            "c": c,
                            "p": p,
                            "b": b,
                            "r": r,
                            "beta": beta,
                            "lambda": lam,
                            "P": P,
                        }
        c += 2
    raise RuntimeError(f"No prime-order pseudo-Mersenne j=0 curve found for k={k}")


# ---------------------------------------------------------------------------
# Sparse univariate F_p[x] polynomial arithmetic for Theorem 1
# ---------------------------------------------------------------------------

def poly_trim(a: List[int], p: int) -> List[int]:
    res = [c % p for c in a]
    while len(res) > 1 and res[-1] == 0:
        res.pop()
    if not res:
        return [0]
    return res


def poly_add(a: List[int], b: List[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_sub(a: List[int], b: List[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    res = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(res, p)


def poly_mul(a: List[int], b: List[int], p: int) -> List[int]:
    if a == [0] or b == [0]:
        return [0]
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            res[i + j] = (res[i + j] + ai * bj) % p
    return poly_trim(res, p)


def poly_scale(a: List[int], s: int, p: int) -> List[int]:
    s %= p
    if s == 0:
        return [0]
    return poly_trim([(c * s) % p for c in a], p)


def poly_eval(a: List[int], x: int, p: int) -> int:
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def poly_deg(a: List[int]) -> int:
    return -1 if a == [0] else len(a) - 1


def poly_nnz(a: List[int]) -> int:
    return sum(1 for c in a if c != 0)


def compute_division_polynomials_a0(p: int, b: int, m_max: int):
    """
    Compute reduced univariate division polynomials on y^2 = x^3 + b (a = 0) over F_p:
      f[m](x) = psi_m(x)        for odd m
      f[m](x) = psi_m(x,y)/(2y) for even m
    Also returns phi_m(x) and reduced g_m(x) where:
      omega_m = y * g_m(x) for odd m
      omega_m = g_m(x)     for even m
    """
    # W(x) = 4*y^2 = 4*x^3 + 4*b
    W = [(4 * b) % p, 0, 0, 4 % p]
    W2 = poly_mul(W, W, p)  # 16*y^4

    f: Dict[int, List[int]] = {}
    f[0] = [0]
    f[1] = [1]
    f[2] = [1]  # psi_2 = 2y * 1
    f[3] = [0, (12 * b) % p, 0, 0, 3 % p]  # 3x^4 + 12bx
    # psi_4 = 4y(x^6 + 20bx^3 - 8b^2) => f[4] = 2(x^6 + 20bx^3 - 8b^2)
    f[4] = [(-16 * b * b) % p, 0, 0, (40 * b) % p, 0, 0, 2 % p]

    # Need up to m_max + 2 to form phi_m and omega_m for m <= m_max
    for n in range(5, m_max + 3):
        if n % 2 == 1:
            m = n // 2
            # psi_{2m+1} = psi_{m+2}*psi_m^3 - psi_{m-1}*psi_{m+1}^3
            t1 = poly_mul(f[m + 2], poly_mul(f[m], poly_mul(f[m], f[m], p), p), p)
            t2 = poly_mul(f[m - 1], poly_mul(f[m + 1], poly_mul(f[m + 1], f[m + 1], p), p), p)
            if m % 2 == 0:
                # m even => m+2 even, m even => (2y)^4 = 16 y^4 = W^2 multiplies t1; m-1, m+1 odd => 1 multiplies t2
                t1 = poly_mul(t1, W2, p)
            else:
                # m odd => m-1 even, m+1 even => (2y)^4 = W^2 multiplies t2
                t2 = poly_mul(t2, W2, p)
            f[n] = poly_sub(t1, t2, p)
        else:
            m = n // 2
            # 2y * psi_{2m} = psi_m * (psi_{m+2}*psi_{m-1}^2 - psi_{m-2}*psi_{m+1}^2)
            # Since psi_{2m} = 2y * f[2m], LHS = 4y^2 * f[2m] = W * f[2m].
            # Wait: check factors of (2y) on RHS!
            # For m even: psi_m = 2y f[m], psi_{m+2} = 2y f[m+2], psi_{m-2} = 2y f[m-2],
            # psi_{m-1}, psi_{m+1} odd => RHS has (2y)*(2y) = 4y^2 = W! Cancels W exactly!
            # For m odd: psi_m odd, psi_{m+2}, psi_{m-2} odd, psi_{m-1} = 2y f[m-1],
            # psi_{m+1} = 2y f[m+1] => RHS has (2y)^2 = 4y^2 = W! Cancels W exactly!
            t1 = poly_mul(f[m + 2], poly_mul(f[m - 1], f[m - 1], p), p)
            t2 = poly_mul(f[m - 2], poly_mul(f[m + 1], f[m + 1], p), p)
            f[n] = poly_mul(f[m], poly_sub(t1, t2, p), p)

    phi_polys: Dict[int, List[int]] = {}
    g_polys: Dict[int, List[int]] = {}
    inv2 = mod_inv(2, p)
    inv4 = mod_inv(4, p)
    for m in range(1, m_max + 1):
        # phi_m = x * psi_m^2 - psi_{m+1} * psi_{m-1}
        fm2 = poly_mul(f[m], f[m], p)
        x_fm2 = [0] + fm2
        prod_adj = poly_mul(f[m + 1], f[m - 1], p)
        if m % 2 == 0:
            # psi_m^2 = W * f[m]^2; psi_{m+1}, psi_{m-1} odd
            phi_polys[m] = poly_sub(poly_mul(x_fm2, W, p), prod_adj, p)
        else:
            # psi_m odd; psi_{m+1}*psi_{m-1} = W * f[m+1]*f[m-1]
            phi_polys[m] = poly_sub(x_fm2, poly_mul(prod_adj, W, p), p)

        # 4y * omega_m = psi_{m+2}*psi_{m-1}^2 - psi_{m-2}*psi_{m+1}^2 (for m >= 2)
        if m == 1:
            g_polys[1] = [1]  # omega_1 = y * 1
        else:
            t1 = poly_mul(f[m + 2], poly_mul(f[m - 1], f[m - 1], p), p)
            t2 = poly_mul(f[m - 2], poly_mul(f[m + 1], f[m + 1], p), p)
            diff = poly_sub(t1, t2, p)
            if m % 2 == 0:
                # m+2, m-2 even => (2y) factor; m-1, m+1 odd => RHS = 2y * diff
                # 4y * omega_m = 2y * diff => omega_m = (1/2) * diff
                g_polys[m] = poly_scale(diff, inv2, p)
            else:
                # m+2, m-2 odd; m-1, m+1 even => (2y)^2 = 4y^2 factor => RHS = 4y^2 * diff
                # 4y * omega_m = 4y^2 * diff => omega_m = y * diff
                g_polys[m] = diff
    return f, phi_polys, g_polys


def verify_theorem1(curves_t1: List[Dict], m_max: int = 12) -> Dict:
    total_poly_checks = 0
    total_point_checks = 0
    max_sparsity_ratio = 0.0
    per_curve_summary = []

    for curve in curves_t1:
        p = curve["p"]
        b = curve["b"]
        P = curve["P"]
        label = curve["label"]
        f, phi_polys, g_polys = compute_division_polynomials_a0(p, b, m_max)

        xP, yP = P
        tP = pow(xP, 3, p)
        Q = P

        for m in range(1, m_max + 1):
            # 1. Exact mu_3 eigencharacter & 3-sparsity check on every monomial
            exp_f = (1 - m * m) % 3
            exp_phi = (m * m) % 3
            for idx, coeff in enumerate(f[m]):
                if coeff != 0:
                    assert idx % 3 == exp_f, f"f[{m}] violates mu_3 grading at x^{idx}"
            for idx, coeff in enumerate(phi_polys[m]):
                if coeff != 0:
                    assert idx % 3 == exp_phi, f"phi[{m}] violates mu_3 grading at x^{idx}"
            for idx, coeff in enumerate(g_polys[m]):
                if coeff != 0:
                    assert idx % 3 == 0, f"omega[{m}] violates mu_3 invariance at x^{idx}"

            deg_f = poly_deg(f[m])
            nnz_f = poly_nnz(f[m])
            assert nnz_f <= (deg_f // 3) + 1

            # Check exact predicted degrees in t = x^3
            if m % 3 != 0:
                pred_deg_t_P = (m * m - 1) // 6 if m % 2 == 1 else (m * m - 4) // 6
                pred_deg_t_Q = (m * m - 1) // 3
                assert deg_f == 3 * pred_deg_t_P
                assert poly_deg(phi_polys[m]) == 3 * pred_deg_t_Q + 1
            else:
                pred_deg_t_P = (m * m - 3) // 6 if m % 2 == 1 else (m * m - 6) // 6
                pred_deg_t_Q = (m * m) // 3
                assert deg_f == 3 * pred_deg_t_P + 1
                assert poly_deg(phi_polys[m]) == 3 * pred_deg_t_Q

            if deg_f >= 6:
                ratio = nnz_f / (deg_f + 1)
                if ratio > max_sparsity_ratio:
                    max_sparsity_ratio = ratio
            total_poly_checks += 1

            # 2. Exact point & quotient evaluation against EC scalar multiplication
            assert Q is not None
            xQ, yQ = Q
            fm_val = poly_eval(f[m], xP, p)
            psi_val = fm_val if m % 2 == 1 else (2 * yP * fm_val) % p
            phi_val = poly_eval(phi_polys[m], xP, p)
            omega_val = (yP * poly_eval(g_polys[m], xP, p)) % p if m % 2 == 1 else poly_eval(g_polys[m], xP, p)

            assert (phi_val * mod_inv((psi_val * psi_val) % p, p)) % p == xQ
            assert (omega_val * mod_inv(pow(psi_val, 3, p), p)) % p == yQ

            # Evaluate R_m(t) purely from t = x^3 coefficients P_m(t), Q_m(t)
            Pm_t = [f[m][3 * j + exp_f] for j in range((deg_f - exp_f) // 3 + 1)]
            Qm_t = [phi_polys[m][3 * j + exp_phi] for j in range((poly_deg(phi_polys[m]) - exp_phi) // 3 + 1)]
            P_val = poly_eval(Pm_t, tP, p)
            Q_val = poly_eval(Qm_t, tP, p)
            even_fac = pow((4 * (tP + b)) % p, 3, p) if m % 2 == 0 else 1
            if m % 3 != 0:
                num_t = (tP * pow(Q_val, 3, p)) % p
                den_t = (pow(P_val, 6, p) * even_fac) % p
            else:
                num_t = pow(Q_val, 3, p)
                den_t = (pow(tP, 2, p) * pow(P_val, 6, p) * even_fac) % p
            Rm_val = (num_t * mod_inv(den_t, p)) % p
            assert Rm_val == pow(xQ, 3, p)
            total_point_checks += 1

            Q = ec_add(Q, P, p)

        per_curve_summary.append({
            "label": label,
            "k": curve["k"],
            "c": curve["c"],
            "b": b,
            "m_max": m_max,
            "f12_deg": poly_deg(f[12]),
            "f12_nnz": poly_nnz(f[12]),
            "phi12_deg": poly_deg(phi_polys[12]),
            "phi12_nnz": poly_nnz(phi_polys[12]),
        })

    return {
        "curves_tested": len(curves_t1),
        "m_max": m_max,
        "total_poly_checks": total_poly_checks,
        "total_point_checks": total_point_checks,
        "all_mu3_graded_and_3sparse": True,
        "max_nnz_over_deg_plus_1_for_deg_ge_6": round(max_sparsity_ratio, 4),
        "curves": per_curve_summary,
    }


# ---------------------------------------------------------------------------
# Theorem 2: Exact interpolation degree & sharp F_p rational degree of B_0(t)
# ---------------------------------------------------------------------------

def lagrange_degree(xs: List[int], ys: List[int], p: int) -> int:
    """Exact degree of the unique interpolating polynomial of degree < len(xs) over F_p."""
    n = len(xs)
    dd = [y % p for y in ys]
    for j in range(1, n):
        for i in range(n - 1, j - 1, -1):
            dd[i] = ((dd[i] - dd[i - 1]) * mod_inv(xs[i] - xs[i - j], p)) % p
    deg = n - 1
    while deg >= 0 and dd[deg] == 0:
        deg -= 1
    return deg


def find_minimal_rational_interp_deg(ts: List[int], vals: List[int], b: int, r: int, p: int) -> Tuple[int, bool]:
    """
    Find the exact minimum integer d >= 0 such that there exist u, v in F_p[t] with
    max(deg u, deg v) <= d, v(t) != 0 and u(t)/v(t) == vals[i] for all t in ts.
    Also verifies for the minimal solution that (t+b)*u(t)^2 - (r/6)^2*v(t)^2 != 0
    in F_p[t] and vanishes at every t in ts.
    """
    m = len(ts)
    for d in range(m):
        ncols = 2 * (d + 1)
        M = []
        for t, val in zip(ts, vals):
            row = [0] * ncols
            tp = 1
            for i in range(d + 1):
                row[i] = tp
                tp = (tp * t) % p
            tp = 1
            neg_val = (-val) % p
            for j in range(d + 1):
                row[d + 1 + j] = (neg_val * tp) % p
                tp = (tp * t) % p
            M.append(row)
        # Gauss-Jordan elimination over F_p
        pivots = []
        row_idx = 0
        for col in range(ncols):
            piv = None
            for i in range(row_idx, m):
                if M[i][col] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[row_idx], M[piv] = M[piv], M[row_idx]
            iv = mod_inv(M[row_idx][col], p)
            M[row_idx] = [(x * iv) % p for x in M[row_idx]]
            for i in range(m):
                if i != row_idx and M[i][col] != 0:
                    fac = M[i][col]
                    M[i] = [(M[i][k] - fac * M[row_idx][k]) % p for k in range(ncols)]
            pivots.append(col)
            row_idx += 1
            if row_idx == m:
                break
        if row_idx == ncols:
            continue
        # Test basis vectors of the nullspace (and small combinations if needed)
        free_cols = [c for c in range(ncols) if c not in pivots]
        basis = []
        for fc in free_cols:
            vec = [0] * ncols
            vec[fc] = 1
            for ri, pc in enumerate(pivots):
                vec[pc] = (-M[ri][fc]) % p
            basis.append(vec)

        candidates = list(basis)
        if len(basis) >= 2:
            candidates.append([(basis[0][k] + basis[1][k]) % p for k in range(ncols)])
            candidates.append([(basis[0][k] + 2 * basis[1][k]) % p for k in range(ncols)])

        for vec in candidates:
            u = poly_trim(vec[: d + 1], p)
            v = poly_trim(vec[d + 1 :], p)
            if v == [0]:
                continue
            valid = True
            for t, val in zip(ts, vals):
                vt = poly_eval(v, t, p)
                if vt == 0 or (poly_eval(u, t, p) * mod_inv(vt, p)) % p != val:
                    valid = False
                    break
            if valid:
                # Verify squaring identity: (t + b)*u(t)^2 - (r/6)^2 * v(t)^2 != 0
                c2 = pow((r * mod_inv(6, p)) % p, 2, p)
                lhs = poly_mul([b % p, 1], poly_mul(u, u, p), p)
                rhs = poly_scale(poly_mul(v, v, p), c2, p)
                diff_poly = poly_sub(lhs, rhs, p)
                non_zero_and_vanishes = (diff_poly != [0]) and all(
                    poly_eval(diff_poly, t, p) == 0 for t in ts
                )
                return d, non_zero_and_vanishes
    raise RuntimeError("No rational interpolant found up to degree |U|-1")


def minimal_curve_poly_degree(pts_dlog: List[Tuple[Tuple[int, int], int]], p: int) -> int:
    """
    Compute the exact minimal Riemann-Roch degree D = deg_E(F) of a polynomial
    F(x, y) = A(x) + y*B(x) in L(D*O) agreeing with dlog mod p on pts_dlog.
    Basis of L(D*O): 1 (wt 0), x (wt 2), y (wt 3), x^2 (wt 4), xy (wt 5), x^3 (wt 6), ...
    We find the smallest D such that the linear system in L(D*O) is consistent.
    """
    m = len(pts_dlog)
    # Build ordered monomials by pole order D = 0, 2, 3, 4, 5, ...
    # At pole order w: even w -> x^(w/2); odd w >= 3 -> y * x^((w-3)/2)
    def eval_mon(w: int, x: int, y: int) -> int:
        if w % 2 == 0:
            return pow(x, w // 2, p)
        return (y * pow(x, (w - 3) // 2, p)) % p

    # Incrementally maintain row-reduced augmented basis in columns (Gaussian elimination over F_p)
    # Easier and fast for m <= 400: binary search on D using rank check!
    def feasible(D: int) -> bool:
        ws = [0] + [w for w in range(2, D + 1)]
        ncols = len(ws)
        # Build augmented matrix (m rows x (ncols + 1) cols)
        M = []
        for (x, y), n in pts_dlog:
            row = [eval_mon(w, x, y) for w in ws] + [n % p]
            M.append(row)
        r_idx = 0
        for col in range(ncols):
            piv = None
            for i in range(r_idx, m):
                if M[i][col] != 0:
                    piv = i
                    break
            if piv is None:
                continue
            M[r_idx], M[piv] = M[piv], M[r_idx]
            iv = mod_inv(M[r_idx][col], p)
            M[r_idx] = [(v * iv) % p for v in M[r_idx]]
            for i in range(r_idx + 1, m):
                if M[i][col] != 0:
                    fac = M[i][col]
                    M[i] = [(M[i][k] - fac * M[r_idx][k]) % p for k in range(ncols + 1)]
            r_idx += 1
            if r_idx == m:
                return True
        for i in range(r_idx, m):
            if M[i][ncols] != 0:
                return False
        return True

    lo, hi = 0, m + 3
    while lo < hi:
        mid = (lo + hi) // 2
        if feasible(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def verify_theorem2(ks: List[int], seed: int = 20260104) -> Dict:
    rng = random.Random(seed)
    results = []
    total_points_checked = 0
    total_subset_checks = 0
    all_sharp_b0 = True

    for k in ks:
        curve = generate_pseudo_mersenne_j0_curve(k)
        p, b, r, beta, lam, P = (
            curve["p"], curve["b"], curve["r"], curve["beta"], curve["lambda"], curve["P"]
        )
        assert r % 6 == 1 and r != p and r < 2 * p

        # Enumerate all r - 1 affine points
        dlog: Dict[Tuple[int, int], int] = {}
        n_to_pt: Dict[int, Tuple[int, int]] = {}
        Q = P
        for n in range(1, r):
            assert Q is not None
            x, y = Q
            assert x != 0 and y != 0
            dlog[Q] = n
            n_to_pt[n] = Q
            Q = ec_add(Q, P, p)
        assert Q is None
        total_points_checked += r - 1

        # 1. Exact [-1]-even collapse A(x) = r/2 and mu_3-orbit sum dichotomy in {r, 2r}
        inv2 = mod_inv(2, p)
        inv3 = mod_inv(3, p)
        half_r = (r * inv2) % p
        beta2 = (beta * beta) % p
        lam2 = (lam * lam) % r
        assert lam + lam2 == r - 1

        count_r = 0
        count_2r = 0
        seen_x: Dict[int, int] = {}
        for (x, y), n in dlog.items():
            neg_n = dlog[(x, (-y) % p)]
            assert n + neg_n == r
            # A(x) = (n + neg_n)/2 = r/2 mod p
            assert ((n + neg_n) * inv2) % p == half_r
            b_val = ((n - half_r) * mod_inv(y, p)) % p
            if x in seen_x:
                assert seen_x[x] == b_val
            else:
                seen_x[x] = b_val

            s3 = n + ((lam * n) % r) + ((lam2 * n) % r)
            assert s3 in (r, 2 * r)
            if s3 == r:
                count_r += 1
            else:
                count_2r += 1

        assert count_r == (r - 1) // 2 and count_2r == (r - 1) // 2

        # 2. Exact polynomial degrees of B(x) and its mu_3 components B_0(t), B_1(t), B_2(t)
        xs = sorted(seen_x.keys())
        deg_B = lagrange_degree(xs, [seen_x[x] for x in xs], p)
        deg_E_full = 2 * deg_B + 3
        lb_full = (r - 1) // 2  # ceil((r - 2) / 2) for odd r
        assert deg_E_full >= lb_full

        t_map: Dict[int, Tuple[int, int, int]] = {}
        for x in xs:
            t = pow(x, 3, p)
            if t in t_map:
                continue
            bx0 = seen_x[x]
            bx1 = seen_x[(beta * x) % p]
            bx2 = seen_x[(beta2 * x) % p]
            B0 = ((bx0 + bx1 + bx2) * inv3) % p
            B1 = ((bx0 + beta2 * bx1 + beta * bx2) * inv3 * mod_inv(x, p)) % p
            B2 = ((bx0 + beta * bx1 + beta2 * bx2) * inv3 * mod_inv((x * x) % p, p)) % p
            t_map[t] = (B0, B1, B2)

        ts = sorted(t_map.keys())
        U_size = len(ts)
        assert U_size == (r - 1) // 6
        deg_B0 = lagrange_degree(ts, [t_map[t][0] for t in ts], p)
        deg_B1 = lagrange_degree(ts, [t_map[t][1] for t in ts], p)
        deg_B2 = lagrange_degree(ts, [t_map[t][2] for t in ts], p)

        # 3. Sharp minimal rational interpolation degree d_rat(B_0) == floor(|U|/2)
        lb_B0_rat = U_size // 2  # == ceil((|U| - 1)/2)
        d_rat_B0, sq_ok = find_minimal_rational_interp_deg(
            ts, [t_map[t][0] for t in ts], b, r, p
        )
        assert sq_ok
        assert d_rat_B0 >= lb_B0_rat
        if d_rat_B0 != lb_B0_rat:
            all_sharp_b0 = False

        # 4. Partial-subset shift-difference bound check (for k <= 7 where r <= 140)
        subset_records = []
        if r <= 140:
            for frac_label, frac in (("half", 0.5), ("three_quarters", 0.75)):
                M = max(3, int(round(frac * (r - 1))))
                chosen_ns = sorted(rng.sample(range(1, r), M))
                in_S = set(chosen_ns)
                # Compute max_c N_S(c)
                counts: Dict[int, int] = {}
                for i in range(M):
                    ni = chosen_ns[i]
                    for j in range(i + 1, M):
                        c_diff = chosen_ns[j] - ni
                        counts[c_diff] = counts.get(c_diff, 0) + 1
                max_Nc = max(counts.values())
                avg_lb = math.ceil(M * (M - 1) / (2 * (r - 2)))
                assert max_Nc >= avg_lb
                D_S = minimal_curve_poly_degree([(n_to_pt[n], n) for n in chosen_ns], p)
                th2_lb = math.ceil(M * (M - 1) / (4 * (r - 2)))
                assert 2 * D_S >= max_Nc
                assert D_S >= th2_lb
                subset_records.append({
                    "frac": frac_label,
                    "M": M,
                    "max_Nc": max_Nc,
                    "proved_lb_D": th2_lb,
                    "exact_min_poly_D": D_S,
                })
                total_subset_checks += 1

        results.append({
            "k": k,
            "c": curve["c"],
            "p": p,
            "b": b,
            "r": r,
            "U_size": U_size,
            "deg_B": deg_B,
            "deg_E_full": deg_E_full,
            "lb_E_full": lb_full,
            "deg_t_B0_B1_B2": [deg_B0, deg_B1, deg_B2],
            "lb_B0_rat": lb_B0_rat,
            "exact_min_rat_deg_B0": d_rat_B0,
            "subset_checks": subset_records,
        })

    return {
        "curves_tested": len(results),
        "total_points_checked": total_points_checked,
        "total_subset_checks": total_subset_checks,
        "all_A_collapse_to_half_r": True,
        "all_mu3_sums_in_r_2r": True,
        "all_B0_rat_deg_sharp_equal_floor_U_div_2": all_sharp_b0,
        "curves": results,
    }


# ---------------------------------------------------------------------------
# Theorem 3: Pseudo-Mersenne folding check & calibrated Pollard rho benchmark
# ---------------------------------------------------------------------------

def verify_pseudo_mersenne_reduction(curves: List[Dict], seed: int = 20260104) -> Dict:
    """Verify exact 2-fold sparse reduction Z = Z_lo + c * Z_hi (mod 2^k - c)."""
    rng = random.Random(seed + 77)
    checks = 0
    for curve in curves:
        k, c, p = curve["k"], curve["c"], curve["p"]
        mask = (1 << k) - 1
        for _ in range(50):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = x * y
            # Two-fold pseudo-Mersenne reduction
            t = (z & mask) + c * (z >> k)
            t = (t & mask) + c * (t >> k)
            while t >= p:
                t -= p
            assert t == z % p
            checks += 1
    return {"curves_checked": len(curves), "total_reduction_checks": checks, "all_exact": True}


def solve_rho_dp(
    p: int,
    r: int,
    beta: int,
    lam: int,
    P: Tuple[int, int],
    Q: Tuple[int, int],
    use_g6: bool,
    rng: random.Random,
    num_steps: int = 128,
) -> Tuple[int, int, int, int]:
    """
    Strictly stateless distinguished-point Pollard rho solver (plain or order-6 G_6-class)
    with restart-based fruitless-cycle handling (DGM 1999 / BLS 2011).
    Returns (recovered_n, ec_ops, fruitless_cycles, wasted_cycle_steps).
    """
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r
    step_pts: List[Tuple[int, int]] = []
    step_ab: List[Tuple[int, int]] = []
    for _ in range(num_steps):
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        while R is None:
            a = rng.randrange(1, r)
            b = rng.randrange(1, r)
            R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        step_pts.append(R)
        step_ab.append((a, b))

    # Calibrate DP rate so average trail length << 2*num_steps (avoiding 2-cycle traps)
    # while remaining small relative to sqrt(r / 6).
    target_trail = min(64.0, max(8.0, math.sqrt(r) / 48.0))
    dp_bits = max(3, int(round(math.log2(target_trail))))
    dp_mask = (1 << dp_bits) - 1

    def canonical_g6(X: Tuple[int, int], a: int, b: int) -> Tuple[Tuple[int, int], int, int]:
        x, y = X
        x1 = (beta * x) % p
        x2 = (beta2 * x) % p
        if x <= x1 and x <= x2:
            cx, ca, cb = x, a, b
        elif x1 <= x and x1 <= x2:
            cx, ca, cb = x1, (a * lam) % r, (b * lam) % r
        else:
            cx, ca, cb = x2, (a * lam2) % r, (b * lam2) % r
        neg_y = p - y
        if neg_y < y:
            return (cx, neg_y), (-ca) % r, (-cb) % r
        return (cx, y), ca, cb

    dp_table: Dict[Tuple[int, int], Tuple[int, int]] = {}
    ec_ops = 0
    fruitless_cycles = 0
    wasted_cycle_steps = 0
    max_trail = max(128, (1 << dp_bits) * 16)

    while True:
        a = rng.randrange(1, r)
        b = rng.randrange(1, r)
        X = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        if X is None:
            continue
        if use_g6:
            X, a, b = canonical_g6(X, a, b)

        recent_set = {X}
        recent_q = [X]
        trail_len = 0
        while trail_len < max_trail:
            if (X[0] & dp_mask) == 0:
                prev = dp_table.get(X)
                if prev is not None:
                    a0, b0 = prev
                    db = (b - b0) % r
                    if db != 0:
                        n_cand = ((a0 - a) * pow(db, r - 2, r)) % r
                        return n_cand, ec_ops, fruitless_cycles, wasted_cycle_steps
                    break
                dp_table[X] = (a, b)
                break

            idx = (X[0] ^ (X[0] >> 7) ^ (X[1] >> 1)) % num_steps
            X_next = ec_add(X, step_pts[idx], p)
            ec_ops += 1
            if X_next is None:
                break
            a_next = (a + step_ab[idx][0]) % r
            b_next = (b + step_ab[idx][1]) % r
            if use_g6:
                X_next, a_next, b_next = canonical_g6(X_next, a_next, b_next)
                if X_next in recent_set:
                    fruitless_cycles += 1
                    wasted_cycle_steps += trail_len + 1
                    break
                recent_set.add(X_next)
                recent_q.append(X_next)
                if len(recent_q) > 16:
                    old = recent_q.pop(0)
                    recent_set.discard(old)
            X, a, b = X_next, a_next, b_next
            trail_len += 1


def ols_slope(xs: List[float], ys: List[float]) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def run_rho_benchmark(ks: List[int], trials: int = 24, seed: int = 20260104) -> Dict:
    rng = random.Random(seed + 1000)
    rows = []
    log_rs = []
    log_plain = []
    log_g6 = []
    total_verified = 0

    for k in ks:
        curve = generate_pseudo_mersenne_j0_curve(k)
        p, b, r, beta, lam, P = (
            curve["p"], curve["b"], curve["r"], curve["beta"], curve["lambda"], curve["P"]
        )
        plain_ops_list = []
        g6_ops_list = []
        fc_total = 0
        esc_total = 0

        for _ in range(trials):
            secret_n = rng.randrange(1, r)
            Q = ec_mul(secret_n, P, p)
            assert Q is not None

            n1, ops1, _, _ = solve_rho_dp(p, r, beta, lam, P, Q, False, rng)
            assert n1 == secret_n and ec_mul(n1, P, p) == Q
            plain_ops_list.append(ops1)
            total_verified += 1

            n2, ops2, fc, esc = solve_rho_dp(p, r, beta, lam, P, Q, True, rng)
            assert n2 == secret_n and ec_mul(n2, P, p) == Q
            g6_ops_list.append(ops2)
            fc_total += fc
            esc_total += esc
            total_verified += 1

        mean_plain = sum(plain_ops_list) / trials
        mean_g6 = sum(g6_ops_list) / trials
        sqrt_r = math.sqrt(r)
        speedup = mean_plain / mean_g6
        log_rs.append(math.log(r))
        log_plain.append(math.log(mean_plain))
        log_g6.append(math.log(mean_g6))

        rows.append({
            "k": k,
            "c": curve["c"],
            "p": p,
            "b": b,
            "r": r,
            "trials": trials,
            "plain_mean_ops": round(mean_plain, 1),
            "plain_over_sqrt_r": round(mean_plain / sqrt_r, 3),
            "g6_mean_ops": round(mean_g6, 1),
            "g6_over_sqrt_r": round(mean_g6 / sqrt_r, 3),
            "speedup_plain_over_g6": round(speedup, 3),
            "g6_fruitless_cycles_total": fc_total,
            "g6_escape_steps_total": esc_total,
        })

    pooled_speedup = sum(row["speedup_plain_over_g6"] for row in rows) / len(rows)
    return {
        "seed": seed,
        "trials_per_k": trials,
        "total_verified_solves": total_verified,
        "ideal_sqrt6": round(math.sqrt(6.0), 4),
        "ideal_plain_const": round(math.sqrt(math.pi / 2.0), 4),
        "ideal_g6_const": round(math.sqrt(math.pi / 12.0), 4),
        "plain_ols_slope": round(ols_slope(log_rs, log_plain), 4),
        "g6_ols_slope": round(ols_slope(log_rs, log_g6), 4),
        "mean_speedup": round(pooled_speedup, 3),
        "by_k": rows,
    }


def main() -> None:
    # secp256k1 parameters (k = 256, p = 2^256 - 2^32 - 977, b = 7)
    secp_p = (1 << 256) - (1 << 32) - 977
    secp_c = (1 << 32) + 977
    secp_r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    secp_Gx = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    secp_Gy = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    secp_curve = {
        "label": "secp256k1",
        "k": 256,
        "c": secp_c,
        "p": secp_p,
        "b": 7,
        "r": secp_r,
        "P": (secp_Gx, secp_Gy),
    }

    t1_curves = []
    for k in (10, 14, 18, 22, 26):
        cv = generate_pseudo_mersenne_j0_curve(k)
        cv["label"] = f"pm_k{k}"
        t1_curves.append(cv)
    t1_curves.append(secp_curve)

    th1 = verify_theorem1(t1_curves, m_max=12)
    th2 = verify_theorem2([5, 6, 7, 8, 9], seed=20260104)
    pm_red = verify_pseudo_mersenne_reduction(t1_curves, seed=20260104)
    rho = run_rho_benchmark([16, 20, 24, 28], trials=20, seed=20260104)

    summary = {
        "ok": True,
        "theorem1_mu3_divpoly": {
            "curves_tested": th1["curves_tested"],
            "m_max": th1["m_max"],
            "total_poly_checks": th1["total_poly_checks"],
            "total_point_checks": th1["total_point_checks"],
            "all_mu3_graded_and_3sparse": th1["all_mu3_graded_and_3sparse"],
            "max_nnz_over_deg_plus_1_for_deg_ge_6": th1["max_nnz_over_deg_plus_1_for_deg_ge_6"],
            "f12_deg": th1["curves"][0]["f12_deg"],
            "f12_nnz": th1["curves"][0]["f12_nnz"],
            "phi12_deg": th1["curves"][0]["phi12_deg"],
            "phi12_nnz": th1["curves"][0]["phi12_nnz"],
        },
        "theorem2_interp_barrier": {
            "curves_tested": th2["curves_tested"],
            "total_points_checked": th2["total_points_checked"],
            "total_subset_checks": th2["total_subset_checks"],
            "all_A_collapse_to_half_r": th2["all_A_collapse_to_half_r"],
            "all_mu3_sums_in_r_2r": th2["all_mu3_sums_in_r_2r"],
            "all_B0_rat_deg_sharp_equal_floor_U_div_2": th2["all_B0_rat_deg_sharp_equal_floor_U_div_2"],
            "exact_B0_rat_degrees": [
                {"k": c["k"], "p": c["p"], "r": c["r"], "U": c["U_size"], "d_rat_B0": c["exact_min_rat_deg_B0"]}
                for c in th2["curves"]
            ],
        },
        "theorem3_pm_and_rho": {
            "pm_reduction_checks": pm_red["total_reduction_checks"],
            "pm_reduction_all_exact": pm_red["all_exact"],
            "rho_verified_solves": rho["total_verified_solves"],
            "plain_ols_slope": rho["plain_ols_slope"],
            "g6_ols_slope": rho["g6_ols_slope"],
            "mean_speedup": rho["mean_speedup"],
            "by_k": [
                {
                    "k": row["k"],
                    "r": row["r"],
                    "plain_mean_ops": row["plain_mean_ops"],
                    "g6_mean_ops": row["g6_mean_ops"],
                    "speedup": row["speedup_plain_over_g6"],
                }
                for row in rho["by_k"]
            ],
        },
    }

    # Print full detailed breakdown to stderr if desired? No, keep stdout strictly JSON for reproducibility!
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Reproducible verifier for T-0104:
Degree-3 CM Self-Endomorphism psi = phi - phi^2 = sqrt(-3) on Prime-Order j = 0
Elliptic Curves E/F_p : y^2 = x^3 + b over Pseudo-Mersenne Primes p = 2^k - c = 1 (mod 3).

Pure Python standard library only. Deterministic, self-contained, fast.
"""

import json
import math
import random
import time

# ---------------------------------------------------------------------------
# Basic Number Theory (Deterministic Primality & Cornacchia for j = 0)
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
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
    while (d & 1) == 0:
        d >>= 1
        s += 1
    # Deterministic bases for all 64-bit integers + standard bases for 256-bit
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for a in bases:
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
    r = pow(a, (p - 1) >> 1, p)
    return -1 if r == p - 1 else r


def sqrt_mod(a: int, p: int) -> int:
    """Tonelli-Shanks square root modulo odd prime p."""
    a %= p
    if a == 0:
        return 0
    if p % 4 == 3:
        r = pow(a, (p + 1) >> 2, p)
        assert (r * r) % p == a
        return r
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) >> 1, p)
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
    assert (r * r) % p == a
    return r


def cube_root_of_unity(p: int) -> int:
    """Return a deterministic primitive cube root of unity beta in F_p (p = 1 mod 3)."""
    exp = (p - 1) // 3
    for g in range(2, p):
        beta = pow(g, exp, p)
        if beta != 1:
            assert (beta * beta + beta + 1) % p == 0
            return beta
    raise ValueError("No cube root of unity found")


def cornacchia_4p(p: int):
    """Solve 4p = A^2 + 3 B^2 with A, B > 0 for prime p = 1 (mod 3)."""
    r0 = sqrt_mod(-3, p)
    if (r0 & 1) == 0:
        r0 = p - r0
    # Now r0^2 = -3 (mod 4p) since r0 is odd and r0^2 = -3 (mod p)
    a = 2 * p
    b = r0
    limit = math.isqrt(4 * p)
    while b > limit:
        a, b = b, a % b
    rem = 4 * p - b * b
    assert rem % 3 == 0
    q = rem // 3
    c = math.isqrt(q)
    assert c * c == q and b * b + 3 * c * c == 4 * p
    return b, c


def j0_twist_orders(p: int):
    """Return the 6 possible orders #E_b(F_p) for y^2 = x^3 + b over p = 1 (mod 3)."""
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


def factor_int(n: int) -> dict:
    """Exact factorization for n up to ~40 bits using trial division + Pollard rho."""
    factors = {}
    d = 2
    while d * d <= n and d < 10000:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2

    def _rho(m: int) -> int:
        if m % 2 == 0:
            return 2
        for c in range(1, 50):
            x = 2
            y = 2
            g = 1
            while g == 1:
                x = (x * x + c) % m
                y = (y * y + c) % m
                y = (y * y + c) % m
                g = math.gcd(abs(x - y), m)
            if 1 < g < m:
                return g
        raise ValueError(f"Failed to factor {m}")

    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            factors[m] = factors.get(m, 0) + 1
        else:
            f = _rho(m)
            stack.append(f)
            stack.append(m // f)
    return factors


def mult_order(a: int, r: int, r_minus_1_factors: dict) -> int:
    """Exact multiplicative order of a in (Z/rZ)*."""
    a %= r
    order = r - 1
    for q, e in r_minus_1_factors.items():
        for _ in range(e):
            if pow(a, order // q, r) == 1:
                order //= q
            else:
                break
    return order


# ---------------------------------------------------------------------------
# Elliptic Curve Arithmetic on E/F_p : y^2 = x^3 + b (a = 0)
# ---------------------------------------------------------------------------

def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        # Point doubling for a = 0
        m = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        m = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    if k == 0 or P is None:
        return None
    if k < 0:
        P = ec_neg(P, p)
        k = -k
    R = None
    Q = P
    while k:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def ec_phi(P, beta: int, p: int):
    if P is None:
        return None
    return ((beta * P[0]) % p, P[1])


def ec_psi_rational(P, b: int, sigma: int, p: int):
    """Exact rational map for psi = phi - phi^2 = sqrt(-3) on y^2 = x^3 + b."""
    if P is None:
        return None
    x, y = P
    if x == 0:
        return None
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    inv3x2 = pow((3 * x2) % p, -1, p)
    x_new = (-(x3 + 4 * b) * inv3x2) % p
    inv3sx3 = pow((3 * sigma * x3) % p, -1, p)
    y_new = (-y * (x3 - 8 * b) * inv3sx3) % p
    return (x_new, y_new)


def delta_psi_t(t: int, b: int, p: int) -> int:
    """Induced degree-3 self-map on G_6-quotient coordinate t = x^3."""
    num = -pow((t + 4 * b) % p, 3, p)
    den = (27 * t * t) % p
    return (num * pow(den, -1, p)) % p


# ---------------------------------------------------------------------------
# Univariate F_p[x] Arithmetic for Exact Cubic Splitting Verification
# ---------------------------------------------------------------------------

def poly_trim(a: list, p: int) -> list:
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mod(a: list, b: list, p: int) -> list:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    db = len(b) - 1
    inv_lb = pow(b[-1], -1, p)
    while len(a) - 1 >= db and a:
        coeff = (a[-1] * inv_lb) % p
        shift = len(a) - 1 - db
        for i in range(db + 1):
            a[shift + i] = (a[shift + i] - coeff * b[i]) % p
        poly_trim_inplace(a)
    return a


def poly_trim_inplace(a: list):
    while a and a[-1] == 0:
        a.pop()


def poly_mul_mod(a: list, b: list, mod_poly: list, p: int) -> list:
    if not a or not b:
        return []
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return poly_mod(res, mod_poly, p)


def poly_pow_x_mod(exp: int, mod_poly: list, p: int) -> list:
    """Compute x^exp mod mod_poly in F_p[x]."""
    res = [1]
    base = poly_mod([0, 1], mod_poly, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod(res, base, mod_poly, p)
        base = poly_mul_mod(base, base, mod_poly, p)
        e >>= 1
    return res


def poly_gcd(a: list, b: list, p: int) -> list:
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        a, b = b, poly_mod(a, b, p)
    if a:
        inv_l = pow(a[-1], -1, p)
        a = [(c * inv_l) % p for c in a]
    return a


def cubic_fiber_unique_root(x_R: int, b: int, p: int):
    """
    For f_R(x) = x^3 + 3*x_R*x^2 + 4*b in F_p[x], compute gcd(x^p - x, f_R(x)).
    Returns (deg_gcd, unique_root_or_None).
    """
    f = [(4 * b) % p, 0, (3 * x_R) % p, 1]
    xp = poly_pow_x_mod(p, f, p)
    # Subtract x
    if len(xp) < 2:
        xp = xp + [0] * (2 - len(xp))
    xp[1] = (xp[1] - 1) % p
    g = poly_gcd(f, xp, p)
    deg = len(g) - 1
    if deg == 1:
        root = (-g[0]) % p
        return 1, root
    return deg, None


# ---------------------------------------------------------------------------
# Pseudo-Mersenne Prime-Order j = 0 Family Instance Generator
# ---------------------------------------------------------------------------

def generate_pm_j0_curve(k: int):
    """
    Find the smallest odd c >= 1 such that p = 2^k - c is prime, p = 1 (mod 3),
    and there exists b >= 2 giving a prime-order j = 0 curve E/F_p : y^2 = x^3 + b
    with #E(F_p) = r prime (r > 3, r != p, cofactor h = 1).
    """
    base = 1 << k
    c = 1
    while True:
        p = base - c
        if p > 7 and (p % 3 == 1) and is_prime(p):
            orders = j0_twist_orders(p)
            prime_orders = [r for r in orders if r > 3 and r != p and is_prime(r)]
            if prime_orders:
                beta = cube_root_of_unity(p)
                sigma = (beta - (beta * beta) % p) % p
                assert (sigma * sigma) % p == (p - 3) % p
                # Find smallest b >= 2 yielding one of the prime orders
                for b in range(2, 500):
                    # Prime order r > 3 forces b to be non-square and non-cube;
                    # we still verify explicitly by point order check!
                    x = 1
                    P = None
                    while x < p:
                        rhs = (x * x * x + b) % p
                        if rhs != 0 and legendre(rhs, p) == 1:
                            y = sqrt_mod(rhs, p)
                            P = (x, y)
                            break
                        x += 1
                    if P is None:
                        continue
                    for r in prime_orders:
                        if ec_mul(r, P, p) is None:
                            # Confirm lambda such that phi(P) = [lambda]P
                            # lambda^2 + lambda + 1 = 0 (mod r)
                            lam_root = sqrt_mod(-3, r)
                            lam1 = ((lam_root - 1) * pow(2, -1, r)) % r
                            lam2 = ((-lam_root - 1) * pow(2, -1, r)) % r
                            phiP = ec_phi(P, beta, p)
                            if ec_mul(lam1, P, p) == phiP:
                                lam = lam1
                            elif ec_mul(lam2, P, p) == phiP:
                                lam = lam2
                            else:
                                continue
                            lam3 = (2 * lam + 1) % r
                            assert (lam3 * lam3) % r == (r - 3) % r
                            assert ec_psi_rational(P, b, sigma, p) == ec_mul(lam3, P, p)
                            return {
                                "k": k,
                                "c": c,
                                "p": p,
                                "b": b,
                                "r": r,
                                "beta": beta,
                                "sigma": sigma,
                                "lambda": lam,
                                "lambda3": lam3,
                                "P": P,
                            }
        c += 2


def get_secp256k1():
    p = (1 << 256) - (1 << 32) - 977
    b = 7
    r = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    Px = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
    Py = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
    beta = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
    lam = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
    sigma = (beta - (beta * beta) % p) % p
    lam3 = (2 * lam + 1) % r
    P = (Px, Py)
    assert (beta * beta + beta + 1) % p == 0
    assert (sigma * sigma) % p == (p - 3) % p
    assert (lam * lam + lam + 1) % r == 0
    assert (lam3 * lam3) % r == (r - 3) % r
    assert ec_phi(P, beta, p) == ec_mul(lam, P, p)
    assert ec_psi_rational(P, b, sigma, p) == ec_mul(lam3, P, p)
    return {
        "k": 256,
        "c": (1 << 32) + 977,
        "p": p,
        "b": b,
        "r": r,
        "beta": beta,
        "sigma": sigma,
        "lambda": lam,
        "lambda3": lam3,
        "P": P,
    }


# ---------------------------------------------------------------------------
# Exact F_p Rank via Row Reduction (for Theorem 2 Finite-Set Degree Checks)
# ---------------------------------------------------------------------------

def fp_matrix_rank(rows: list, n_cols: int, p: int) -> int:
    """Exact rank over F_p using incremental Gaussian elimination."""
    pivots = {}  # col -> normalized row (pivot == 1)
    for row in rows:
        cur = row[:]
        for col in sorted(pivots.keys()):
            val = cur[col]
            if val:
                prow = pivots[col]
                for j in range(col, n_cols):
                    cur[j] = (cur[j] - val * prow[j]) % p
        # Find first nonzero entry
        pcol = -1
        for j in range(n_cols):
            if cur[j]:
                pcol = j
                break
        if pcol != -1:
            inv = pow(cur[pcol], -1, p)
            for j in range(pcol, n_cols):
                cur[j] = (cur[j] * inv) % p
            pivots[pcol] = cur
            if len(pivots) == n_cols:
                return n_cols
    return len(pivots)


def check_quotient_poly_degree_barrier(curve: dict):
    """
    On T_S = {x^3 : (x, y) in E(F_p) \ {O}} (size M = (r - 1)/6),
    verify Theorem 2: NO non-constant polynomial P(t) in F_p[t] of degree d < ceil(M/3)
    satisfies P(delta_psi(t)) = P(t) on all of T_S, and find exact d_min.
    """
    p, b, r, P = curve["p"], curve["b"], curve["r"], curve["P"]
    t_set = set()
    cur = P
    for _ in range(r - 1):
        t_set.add(pow(cur[0], 3, p))
        cur = ec_add(cur, P, p)
    t_list = sorted(t_set)
    M = len(t_list)
    assert M == (r - 1) // 6
    bound = (M + 2) // 3  # ceil(M / 3)
    dt_list = [delta_psi_t(t, b, p) for t in t_list]

    # Build columns j = 1 .. M iteratively and find exact first degree where rank < d
    pivots = {}
    d_min = None
    max_d_tested = M
    # Precompute powers
    t_pow = [1] * M
    dt_pow = [1] * M
    # Work on transpose: rows are basis vectors j=1..d, columns are points i=0..M-1
    # Linear independence of columns j=1..d <=> linear independence of rows j=1..d
    for d in range(1, max_d_tested + 1):
        vec = [0] * M
        for i in range(M):
            t_pow[i] = (t_pow[i] * t_list[i]) % p
            dt_pow[i] = (dt_pow[i] * dt_list[i]) % p
            vec[i] = (dt_pow[i] - t_pow[i]) % p
        # Reduce vec against existing basis pivots
        for col in sorted(pivots.keys()):
            val = vec[col]
            if val:
                prow = pivots[col]
                for i in range(col, M):
                    vec[i] = (vec[i] - val * prow[i]) % p
        pcol = -1
        for i in range(M):
            if vec[i]:
                pcol = i
                break
        if pcol == -1:
            d_min = d
            break
        inv = pow(vec[pcol], -1, p)
        for i in range(pcol, M):
            vec[i] = (vec[i] * inv) % p
        pivots[pcol] = vec

    if d_min is None:
        d_min = M  # Full cycle on T_S; only constant polynomials up to degree M-1
    return {
        "k": curve["k"],
        "r": r,
        "M_orbits": M,
        "proved_lower_bound": bound,
        "exact_d_min": d_min,
        "barrier_satisfied": d_min >= bound,
    }


def check_curve_regular_LDO_barrier(curve: dict):
    """
    On full S = E(F_p) \ {O} (size r - 1), verify Theorem 2 for L(D*O):
    NO non-constant I in L(D*O) with D < ceil((r - 1)/3) satisfies I(psi(Q)) = I(Q) on S.
    Basis of L(D*O) \ {1} has D - 1 functions ordered by pole order at O:
    2: x, 3: y, 4: x^2, 5: x*y, 6: x^3, 7: x^2*y, ...
    """
    p, b, r, sigma, P = curve["p"], curve["b"], curve["r"], curve["sigma"], curve["P"]
    pts = []
    cur = P
    for _ in range(r - 1):
        pts.append(cur)
        cur = ec_add(cur, P, p)
    psi_pts = [ec_psi_rational(Q, b, sigma, p) for Q in pts]
    S = r - 1
    bound = (S + 2) // 3  # ceil((r - 1) / 3)
    D_test = bound - 1  # largest pole order strictly below bound

    pivots = {}
    independent_all = True
    for pole_ord in range(2, D_test + 1):
        vec = [0] * S
        if pole_ord % 2 == 0:
            e = pole_ord // 2
            for i in range(S):
                v1 = pow(psi_pts[i][0], e, p)
                v0 = pow(pts[i][0], e, p)
                vec[i] = (v1 - v0) % p
        else:
            e = (pole_ord - 3) // 2
            for i in range(S):
                v1 = (pow(psi_pts[i][0], e, p) * psi_pts[i][1]) % p
                v0 = (pow(pts[i][0], e, p) * pts[i][1]) % p
                vec[i] = (v1 - v0) % p
        for col in sorted(pivots.keys()):
            val = vec[col]
            if val:
                prow = pivots[col]
                for i in range(col, S):
                    vec[i] = (vec[i] - val * prow[i]) % p
        pcol = -1
        for i in range(S):
            if vec[i]:
                pcol = i
                break
        if pcol == -1:
            independent_all = False
            break
        inv = pow(vec[pcol], -1, p)
        for i in range(pcol, S):
            vec[i] = (vec[i] * inv) % p
        pivots[pcol] = vec

    return {
        "k": curve["k"],
        "r": r,
        "S_size": S,
        "proved_LDO_bound": bound,
        "D_tested": D_test,
        "full_rank_below_bound": independent_all,
    }


# ---------------------------------------------------------------------------
# Calibrated Pollard Rho Baseline: Plain vs G_6-Class vs psi-Augmented G_6
# ---------------------------------------------------------------------------

def canonical_g6(R, beta: int, beta2: int, lam: int, lam2: int, p: int, r: int):
    """
    Return canonical G_6-orbit representative (x_min, y_min) together with the
    unit multiplier u in {+-1, +-lam, +-lam^2} mod r such that R_canon = [u]R.
    """
    x, y = R
    x0 = x
    x1 = (beta * x) % p
    x2 = (beta2 * x) % p
    if x0 <= x1 and x0 <= x2:
        xc, u = x0, 1
    elif x1 <= x0 and x1 <= x2:
        xc, u = x1, lam
    else:
        xc, u = x2, lam2
    if y > p - y:
        yc = p - y
        u = (r - u) % r
    else:
        yc = y
    return (xc, yc), u


def pollard_rho_solve(curve: dict, Q, mode: str, rng: random.Random):
    """
    Solve Q = [n]P on prime-order j = 0 curve using distinguished-point Pollard rho.
    Modes:
      - 'plain': 16-branch r-adding walk without automorphism reduction
      - 'g6': 16-branch r-adding walk over G_6 orbits with cycle-escape handling
      - 'g6_psi': 16-branch G_6 walk where 4 branches apply psi = sqrt(-3) + M_j
    Counts every EC addition and every explicit psi evaluation.
    """
    p, b, r, P = curve["p"], curve["b"], curve["r"], curve["P"]
    beta, sigma, lam, lam3 = curve["beta"], curve["sigma"], curve["lambda"], curve["lambda3"]
    beta2 = (beta * beta) % p
    lam2 = (lam * lam) % r

    # Precompute 16 random additive jumps M_j = u_j P + v_j Q
    num_branches = 16
    jumps = []
    for _ in range(num_branches):
        uj = rng.randrange(1, r)
        vj = rng.randrange(1, r)
        Mj = ec_add(ec_mul(uj, P, p), ec_mul(vj, Q, p), p)
        jumps.append((uj, vj, Mj))

    # Distinguished-point mask (~1/16 to 1/32 of points, keeping table tiny)
    dp_bits = max(3, (curve["k"] // 2) - 5)
    dp_mask = (1 << dp_bits) - 1
    max_walk_before_restart = max(128, (1 << dp_bits) * 20)

    dp_table = {}
    ec_ops = 0
    psi_ops = 0
    restarts = 0
    cycle_escapes = 0

    while True:
        a = rng.randrange(1, r)
        bb = rng.randrange(1, r)
        R = ec_add(ec_mul(a, P, p), ec_mul(bb, Q, p), p)
        if R is None:
            continue
        if mode != "plain":
            R, u = canonical_g6(R, beta, beta2, lam, lam2, p, r)
            a = (a * u) % r
            bb = (bb * u) % r

        steps_this_walk = 0
        # Short ring buffer to detect and escape fruitless 2/3-cycles in G_6 mode
        recent = []

        while steps_this_walk < max_walk_before_restart:
            if R is None:
                restarts += 1
                break
            if (R[0] & dp_mask) == 0:
                if R in dp_table:
                    a0, b0 = dp_table[R]
                    db = (bb - b0) % r
                    if db != 0:
                        n_cand = ((a0 - a) * pow(db, -1, r)) % r
                        if ec_mul(n_cand, P, p) == Q:
                            return {
                                "n": n_cand,
                                "ec_ops": ec_ops,
                                "psi_ops": psi_ops,
                                "total_ops": ec_ops + psi_ops,
                                "restarts": restarts,
                                "cycle_escapes": cycle_escapes,
                            }
                    restarts += 1
                    break
                dp_table[R] = (a, bb)

            idx = (R[0] >> dp_bits) & (num_branches - 1)
            uj, vj, Mj = jumps[idx]

            if mode == "g6_psi" and idx < 2:
                # Apply pure degree-3 endomorphism psi (1 op per step, fair step comparison)
                R_next = ec_psi_rational(R, b, sigma, p)
                psi_ops += 1
                a = (a * lam3) % r
                bb = (bb * lam3) % r
            else:
                R_next = ec_add(R, Mj, p)
                ec_ops += 1
                a = (a + uj) % r
                bb = (bb + vj) % r

            if R_next is None:
                restarts += 1
                break

            if mode != "plain":
                R_next, u = canonical_g6(R_next, beta, beta2, lam, lam2, p, r)
                a = (a * u) % r
                bb = (bb * u) % r
                if R_next[0] in recent:
                    # Deterministic escape step using double-and-add jump
                    cycle_escapes += 1
                    R_next = ec_add(R_next, R_next, p)
                    ec_ops += 1
                    a = (2 * a) % r
                    bb = (2 * bb) % r
                    if R_next is None:
                        restarts += 1
                        break
                    R_next, u = canonical_g6(R_next, beta, beta2, lam, lam2, p, r)
                    a = (a * u) % r
                    bb = (bb * u) % r
                recent.append(R_next[0])
                if len(recent) > 6:
                    recent.pop(0)

            R = R_next
            steps_this_walk += 1
        else:
            restarts += 1


def ols_slope(xs: list, ys: list) -> float:
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


# ---------------------------------------------------------------------------
# Main Verification Suite
# ---------------------------------------------------------------------------

def main():
    t0 = time.time()
    rng = random.Random(20261211)

    ks = [7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 28, 32]
    curves = [generate_pm_j0_curve(k) for k in ks]
    curves.append(get_secp256k1())

    # 1. Exact psi = sqrt(-3) algebra, sextic non-residue, and (1,2) cubic-fiber rigidity
    total_psi_checks = 0
    total_fiber_checks = 0
    total_leakage_queries = 0
    psi_violations = 0
    fiber_violations = 0
    leakage_anomalies = 0
    sextic_nonresidue_all = True
    orbit_orders = []

    for cv in curves:
        p, b, r, beta, sigma = cv["p"], cv["b"], cv["r"], cv["beta"], cv["sigma"]
        lam, lam3, P = cv["lambda"], cv["lambda3"], cv["P"]
        inv_lam3 = pow(lam3, -1, r)

        # Check sextic non-residue condition (Theorem 1b)
        is_qnr = (legendre(b, p) == -1)
        is_cnr = (pow(b, (p - 1) // 3, p) != 1)
        if not (is_qnr and is_cnr):
            sextic_nonresidue_all = False

        # Choose exhaustive points for k <= 10, else deterministic sample
        if cv["k"] <= 10:
            test_pts = []
            cur = P
            for _ in range(r - 1):
                test_pts.append(cur)
                cur = ec_add(cur, P, p)
        else:
            n_samp = 40 if cv["k"] == 256 else 120
            test_pts = [ec_mul(rng.randrange(1, r), P, p) for _ in range(n_samp)]

        for R in test_pts:
            # Verify psi rational map == phi(R) - phi^2(R) == [lam3]R and delta_psi(t)
            psi_rat = ec_psi_rational(R, b, sigma, p)
            psi_end = ec_add(ec_phi(R, beta, p), ec_neg(ec_phi(ec_phi(R, beta, p), beta, p), p), p)
            if psi_rat != psi_end:
                psi_violations += 1
            if ec_psi_rational(psi_rat, b, sigma, p) != ec_mul(r - 3, R, p):
                psi_violations += 1
            tR = pow(R[0], 3, p)
            if delta_psi_t(tR, b, p) != pow(psi_rat[0], 3, p):
                psi_violations += 1
            total_psi_checks += 1

            # Verify cubic fiber f_R(x) = x^3 + 3 x_R x^2 + 4b splitting (1,2) & discriminant
            xR, yR = R
            disc_formula = (-432 * b * (pow(xR, 3, p) + b)) % p
            disc_sq_form = (pow(12 * sigma * yR, 2, p) * b) % p
            if disc_formula != disc_sq_form or legendre(disc_formula, p) != -1:
                fiber_violations += 1
            deg_g, x0 = cubic_fiber_unique_root(xR, b, p)
            if deg_g != 1 or x0 is None:
                fiber_violations += 1
            else:
                x0_3 = pow(x0, 3, p)
                y0 = (-3 * sigma * x0_3 * yR * pow((x0_3 - 8 * b) % p, -1, p)) % p
                pre = (x0, y0)
                if (y0 * y0 - (x0_3 + b)) % p != 0 or ec_psi_rational(pre, b, sigma, p) != R:
                    fiber_violations += 1
                # Spot-check [inv_lam3]R == pre on smaller/medium curves
                if cv["k"] <= 24 and ec_mul(inv_lam3, R, p) != pre:
                    fiber_violations += 1
            total_fiber_checks += 1

        # Local sqrt(-3)-adic digit leakage check (30 targets per curve, k >= 10)
        if cv["k"] >= 10:
            n_targets = 10 if cv["k"] == 256 else 25
            for _ in range(n_targets):
                n_secret = rng.randrange(4, r - 4)
                Q = ec_mul(n_secret, P, p)
                for d in (-1, 0, 1):
                    T = ec_add(Q, ec_mul(-d, P, p), p)
                    disc_T = (-432 * b * (pow(T[0], 3, p) + b)) % p
                    deg_g, _ = cubic_fiber_unique_root(T[0], b, p)
                    total_leakage_queries += 1
                    if deg_g != 1 or legendre(disc_T, p) != -1:
                        leakage_anomalies += 1

        # Exact multiplicative order of lambda3 and lambda3 mod mu_6 (for k <= 32)
        if cv["k"] <= 32:
            fac = factor_int(r - 1)
            ord_l3 = mult_order(lam3, r, fac)
            # Order of lambda3^6 = (-3)^3 = -27 mod r gives order of lambda3 modulo mu_6!
            # Wait: mu_6 has order 6, so lambda3^m in mu_6 <=> (lambda3^m)^6 = 1 <=> (lambda3^6)^m = 1
            ord_mod_mu6 = mult_order(pow(lam3, 6, r), r, fac)
            orbit_orders.append({
                "k": cv["k"],
                "c": cv["c"],
                "r": r,
                "ord_lambda3": ord_l3,
                "ord_mod_mu6": ord_mod_mu6,
                "ratio_r_over_6_ord": round(((r - 1) // 6) / ord_mod_mu6, 4),
            })

    # 2. Exact F_p Linear Algebra verification of Theorem 2 (degree barriers)
    quotient_degree_results = [check_quotient_poly_degree_barrier(cv) for cv in curves if cv["k"] in (7, 8, 9, 10)]
    ldo_degree_results = [check_curve_regular_LDO_barrier(cv) for cv in curves if cv["k"] in (7, 8)]

    # 3. Calibrated Pollard Rho benchmark: plain vs G_6 vs psi-augmented G_6 (k = 16..24)
    rho_curves = [cv for cv in curves if cv["k"] in (16, 18, 20, 22, 24)]
    rho_trials = 40
    rho_summary = []
    verified_dlogs = 0
    total_dlogs = 0

    log_r_vals = []
    log_plain = []
    log_g6 = []
    log_g6_psi = []

    for cv in rho_curves:
        r, p, P = cv["r"], cv["p"], cv["P"]
        sq_r = math.sqrt(r)
        acc = {"plain": [], "g6": [], "g6_psi": []}
        psi_counts = []
        escapes_g6 = 0
        escapes_psi = 0

        for _ in range(rho_trials):
            n_secret = rng.randrange(2, r - 1)
            Q = ec_mul(n_secret, P, p)
            for mode in ("plain", "g6", "g6_psi"):
                res = pollard_rho_solve(cv, Q, mode, rng)
                total_dlogs += 1
                if res["n"] == n_secret and ec_mul(res["n"], P, p) == Q:
                    verified_dlogs += 1
                acc[mode].append(res["total_ops"])
                if mode == "g6":
                    escapes_g6 += res["cycle_escapes"]
                elif mode == "g6_psi":
                    escapes_psi += res["cycle_escapes"]
                    psi_counts.append(res["psi_ops"])

        m_plain = sum(acc["plain"]) / rho_trials
        m_g6 = sum(acc["g6"]) / rho_trials
        m_g6_psi = sum(acc["g6_psi"]) / rho_trials

        log_r_vals.append(math.log(r))
        log_plain.append(math.log(m_plain))
        log_g6.append(math.log(m_g6))
        log_g6_psi.append(math.log(m_g6_psi))

        rho_summary.append({
            "k": cv["k"],
            "p": p,
            "c": cv["c"],
            "b": cv["b"],
            "r": r,
            "plain_mean_ops": round(m_plain, 2),
            "g6_mean_ops": round(m_g6, 2),
            "g6_psi_mean_ops": round(m_g6_psi, 2),
            "plain_over_sqrtr": round(m_plain / sq_r, 4),
            "g6_over_sqrtr": round(m_g6 / sq_r, 4),
            "g6_psi_over_sqrtr": round(m_g6_psi / sq_r, 4),
            "speedup_g6_vs_plain": round(m_plain / m_g6, 4),
            "ratio_g6_psi_vs_g6": round(m_g6_psi / m_g6, 4),
            "mean_psi_evals": round(sum(psi_counts) / rho_trials, 2),
            "g6_cycle_escapes": escapes_g6,
            "g6_psi_cycle_escapes": escapes_psi,
        })

    slope_plain = round(ols_slope(log_r_vals, log_plain), 4)
    slope_g6 = round(ols_slope(log_r_vals, log_g6), 4)
    slope_g6_psi = round(ols_slope(log_r_vals, log_g6_psi), 4)

    elapsed = round(time.time() - t0, 2)

    out = {
        "ok": (
            sextic_nonresidue_all
            and psi_violations == 0
            and fiber_violations == 0
            and leakage_anomalies == 0
            and all(x["barrier_satisfied"] for x in quotient_degree_results)
            and all(x["full_rank_below_bound"] for x in ldo_degree_results)
            and verified_dlogs == total_dlogs
        ),
        "curves_tested": len(curves),
        "sextic_nonresidue_all": sextic_nonresidue_all,
        "total_psi_checks": total_psi_checks,
        "psi_violations": psi_violations,
        "total_fiber_checks": total_fiber_checks,
        "fiber_violations": fiber_violations,
        "total_leakage_queries": total_leakage_queries,
        "leakage_anomalies": leakage_anomalies,
        "quotient_degree_barrier_passed": all(x["barrier_satisfied"] for x in quotient_degree_results),
        "ldo_degree_barrier_passed": all(x["full_rank_below_bound"] for x in ldo_degree_results),
        "verified_dlogs": verified_dlogs,
        "total_dlogs": total_dlogs,
        "slope_plain": slope_plain,
        "slope_g6": slope_g6,
        "slope_g6_psi": slope_g6_psi,
    }

    # Print detailed diagnostics first, then final compact JSON on the last line
    print("# Detailed diagnostics (non-JSON-checked):")
    print("# Orbit orders:", json.dumps(orbit_orders))
    print("# Quotient poly degree barrier:", json.dumps(quotient_degree_results))
    print("# L(D*O) degree barrier:", json.dumps(ldo_degree_results))
    print("# Pollard rho summary:", json.dumps(rho_summary))
    print(f"# Elapsed: {elapsed}s")
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

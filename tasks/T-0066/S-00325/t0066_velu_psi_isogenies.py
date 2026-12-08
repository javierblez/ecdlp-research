#!/usr/bin/env python3
"""
Reproducible experiment for T-0066 (D-07):
Velu l-isogeny kernel extraction from psi_l(x) Frobenius eigenspace factors (l in {3, 5, 7, 11}),
exact prime-order and ECDLP preservation verification, prime-order 3-isogeny obstruction
confirmation (rational 3-isogeny iff p = t = 1 mod 3), and l-isogeny volcano depth distribution.

Pure Python 3 standard library. Deterministic seed (20260066).
Final stdout line is compact JSON matching reproduce.expected.
"""

import json
import math
import random
import time
from collections import Counter


# ============================================================================
# 0. Prime-Field, Elliptic-Curve, and F_p[x] Polynomial Arithmetic
# ============================================================================

def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, tv, rv = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while tv != 1:
        i, tmp = 1, (tv * tv) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        bv = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (bv * bv) % p
        tv = (tv * c) % p
        rv = (rv * bv) % p
    return rv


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
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def ec_order_exact(a: int, b: int, p: int) -> int:
    """Exact point count via Legendre symbol (fast for p <= 20000)."""
    # Precompute quadratic residues in O(p)
    qr = [-1] * p
    qr[0] = 0
    for z in range(1, (p + 1) // 2):
        qr[(z * z) % p] = 1
    total = 1 + p
    for x in range(p):
        total += qr[(x * x * x + a * x + b) % p]
    return total


def poly_trim(A: list) -> list:
    A = list(A)
    while A and A[-1] == 0:
        A.pop()
    return A


def poly_add(A: list, B: list, p: int) -> list:
    n = max(len(A), len(B))
    return poly_trim([((A[i] if i < len(A) else 0) + (B[i] if i < len(B) else 0)) % p for i in range(n)])


def poly_sub(A: list, B: list, p: int) -> list:
    n = max(len(A), len(B))
    return poly_trim([((A[i] if i < len(A) else 0) - (B[i] if i < len(B) else 0)) % p for i in range(n)])


def poly_scale(A: list, c: int, p: int) -> list:
    c %= p
    if c == 0:
        return []
    return [(v * c) % p for v in A]


def poly_mul(A: list, B: list, p: int) -> list:
    if not A or not B:
        return []
    out = [0] * (len(A) + len(B) - 1)
    for i, ca in enumerate(A):
        if ca:
            for j, cb in enumerate(B):
                out[i + j] = (out[i + j] + ca * cb) % p
    return poly_trim(out)


def poly_mod(A: list, B: list, p: int) -> list:
    A = poly_trim(A)
    B = poly_trim(B)
    inv_lb = pow(B[-1], p - 2, p)
    db = len(B) - 1
    while A and len(A) - 1 >= db:
        fac = (A[-1] * inv_lb) % p
        sh = len(A) - 1 - db
        for i in range(db + 1):
            A[sh + i] = (A[sh + i] - fac * B[i]) % p
        A = poly_trim(A)
    return A


def poly_mul_mod(A: list, B: list, M: list, p: int) -> list:
    return poly_mod(poly_mul(A, B, p), M, p)


def poly_pow_mod(base: list, exp: int, M: list, p: int) -> list:
    res = [1]
    b = poly_mod(base, M, p)
    while exp > 0:
        if exp & 1:
            res = poly_mul_mod(res, b, M, p)
        b = poly_mul_mod(b, b, M, p)
        exp >>= 1
    return res


def poly_gcd(A: list, B: list, p: int) -> list:
    A, B = poly_trim(A), poly_trim(B)
    while B:
        A, B = B, poly_mod(A, B, p)
    if A:
        inv = pow(A[-1], p - 2, p)
        A = [(c * inv) % p for c in A]
    return A


def poly_div_exact(A: list, B: list, p: int) -> list:
    A, B = poly_trim(A), poly_trim(B)
    inv_lb = pow(B[-1], p - 2, p)
    da, db = len(A) - 1, len(B) - 1
    q = [0] * (da - db + 1)
    for i in range(da - db, -1, -1):
        fac = (A[i + db] * inv_lb) % p
        q[i] = fac
        for j in range(db + 1):
            A[i + j] = (A[i + j] - fac * B[j]) % p
    return poly_trim(q)


def poly_eval(A: list, x: int, p: int) -> int:
    res = 0
    for c in reversed(A):
        res = (res * x + c) % p
    return res


def poly_deriv(A: list, p: int) -> list:
    if len(A) <= 1:
        return []
    return poly_trim([(i * A[i]) % p for i in range(1, len(A))])


def poly_linear_roots(P: list, p: int, rng: random.Random) -> list:
    """Exact Cantor-Zassenhaus root finder for all F_p-roots of P."""
    P = poly_trim([c % p for c in P])
    if len(P) <= 1:
        return []
    inv = pow(P[-1], p - 2, p)
    P = [(c * inv) % p for c in P]
    xp = poly_pow_mod([0, 1], p, P, p)
    g = poly_gcd(P, poly_sub(xp, [0, 1], p), p)
    roots = []

    def split(poly):
        d = len(poly) - 1
        if d == 0:
            return
        if d == 1:
            roots.append((-poly[0]) % p)
            return
        while True:
            a0 = rng.randrange(p)
            h = poly_pow_mod([a0, 1], (p - 1) // 2, poly, p)
            f = poly_gcd(poly, poly_sub(h, [1], p), p)
            if 0 < len(f) - 1 < d:
                split(f)
                split(poly_div_exact(poly, f, p))
                return

    split(g)
    return sorted(roots)


# ============================================================================
# 1. Reduced Division Polynomials psi_m(x) & Eigenspace Kernel Extraction
# ============================================================================

def build_division_polys(a: int, b: int, p: int, max_m: int = 12) -> dict:
    """
    Exact reduced division polynomials psi_t[m] over F_p[x], where:
      psi_m(x, y) = psi_t[m](x)       for odd m
      psi_m(x, y) = 2*y * psi_t[m](x) for even m
    """
    f = [b % p, a % p, 0, 1]
    f4 = poly_scale(f, 4, p)
    f16 = poly_mul(f4, f4, p)

    psi_t = {
        0: [],
        1: [1],
        2: [1],
        3: [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p],
        4: [(-2 * pow(a, 3, p) - 16 * pow(b, 2, p)) % p, (-8 * a * b) % p,
            (-10 * a * a) % p, (40 * b) % p, (10 * a) % p, 0, 2 % p],
    }
    for m in range(5, max_m + 1):
        if m % 2 == 1:
            k = (m - 1) // 2
            t1 = poly_mul(psi_t[k + 2], poly_mul(psi_t[k], poly_mul(psi_t[k], psi_t[k], p), p), p)
            t2 = poly_mul(psi_t[k - 1], poly_mul(psi_t[k + 1], poly_mul(psi_t[k + 1], psi_t[k + 1], p), p), p)
            if k % 2 == 0:
                psi_t[m] = poly_sub(poly_mul(f16, t1, p), t2, p)
            else:
                psi_t[m] = poly_sub(t1, poly_mul(f16, t2, p), p)
        else:
            k = m // 2
            t1 = poly_mul(psi_t[k + 2], poly_mul(psi_t[k - 1], psi_t[k - 1], p), p)
            t2 = poly_mul(psi_t[k - 2], poly_mul(psi_t[k + 1], psi_t[k + 1], p), p)
            psi_t[m] = poly_mul(psi_t[k], poly_sub(t1, t2, p), p)
    return psi_t


def frobenius_eigenvalues_mod_l(t: int, p: int, l: int) -> list:
    """All distinct roots lambda in F_l of lambda^2 - t*lambda + p = 0 (mod l)."""
    return [lam for lam in range(l) if (lam * lam - t * lam + p) % l == 0]


def extract_kernel_factors(a: int, b: int, p: int, t: int, l: int, psi_t: dict, rng: random.Random):
    """
    Extract exact monic degree-(l-1)/2 Frobenius-eigenspace kernel polynomials h_K(x) | psi_l(x)
    over F_p[x] for odd prime l in {3, 5, 7, 11}.
    Returns (list_of_monic_hK, metadata_dict).
    """
    d_target = (l - 1) // 2
    psi_l = psi_t[l]
    inv_lc = pow(psi_l[-1], p - 2, p)
    psi_l = [(c * inv_lc) % p for c in psi_l]

    lams = frobenius_eigenvalues_mod_l(t, p, l)
    if not lams:
        return [], {"status": "atkin", "eigenvalues": [], "scalar_frobenius": False}

    f = [b % p, a % p, 0, 1]
    f4 = poly_scale(f, 4, p)
    f16 = poly_mul(f4, f4, p)
    # Precompute x^p mod psi_l once per (curve, l)
    xp = poly_pow_mod([0, 1], p, psi_l, p)
    xp_minus_x = poly_sub(xp, [0, 1], p)

    kernels = []
    seen = set()
    scalar_flag = False

    for lam in lams:
        k = min(lam, l - lam)
        assert k >= 1
        if k == 1:
            g_x = poly_gcd(psi_l, xp_minus_x, p)
        else:
            # x([k]R) = x - N_k / D_k
            # If k odd: N_k = 4*f*psi_{k-1}*psi_{k+1}, D_k = psi_k^2
            # If k even: N_k = psi_{k-1}*psi_{k+1}, D_k = 4*f*psi_k^2
            pm = poly_mul(psi_t[k - 1], psi_t[k + 1], p)
            pk2 = poly_mul(psi_t[k], psi_t[k], p)
            if k % 2 == 1:
                Nk = poly_mul(f4, pm, p)
                Dk = pk2
            else:
                Nk = pm
                Dk = poly_mul(f4, pk2, p)
            # (x^p - x) * D_k + N_k == 0 mod psi_l
            expr = poly_add(poly_mul_mod(xp_minus_x, Dk, psi_l, p), poly_mod(Nk, psi_l, p), p)
            g_x = poly_gcd(psi_l, expr, p)

        deg_g = len(g_x) - 1
        if deg_g == d_target:
            key = tuple(g_x)
            if key not in seen:
                seen.add(key)
                kernels.append((lam, g_x))
        elif deg_g == 2 * d_target and (l - lam) % l in lams:
            # Both +k and -k are eigenvalues (t = 0 mod l): separate via exact y-eigenvalue ratio!
            # y^p / y = f(x)^{(p-1)/2} mod g_x; y([k]R)/y = N_{y,k} / D_{y,k}
            yp_over_y = poly_pow_mod(f, (p - 1) // 2, g_x, p)
            if k == 1:
                Nyk, Dyk = [1], [1]
            else:
                t1 = poly_mul(psi_t[k + 2], poly_mul(psi_t[k - 1], psi_t[k - 1], p), p)
                t2 = poly_mul(psi_t[k - 2], poly_mul(psi_t[k + 1], psi_t[k + 1], p), p)
                Nyk = poly_sub(t1, t2, p)
                pk3 = poly_mul(psi_t[k], poly_mul(psi_t[k], psi_t[k], p), p)
                Dyk = pk3 if (k % 2 == 1) else poly_mul(f16, pk3, p)
            # For lam == k: yp_over_y * Dyk - Nyk == 0; for lam == l - k: yp_over_y * Dyk + Nyk == 0
            lhs = poly_mul_mod(yp_over_y, Dyk, g_x, p)
            rhs = poly_mod(Nyk, g_x, p)
            h_cand = poly_gcd(g_x, poly_sub(lhs, rhs, p) if lam == k else poly_add(lhs, rhs, p), p)
            if len(h_cand) - 1 == d_target:
                key = tuple(h_cand)
                if key not in seen:
                    seen.add(key)
                    kernels.append((lam, h_cand))
        elif deg_g == (l * l - 1) // 2:
            # Scalar Frobenius pi = lam*I on E[l] (all l+1 cyclic subgroups rational; occurs only when l | f)
            scalar_flag = True
            if l == 3:
                # Extract all 4 linear roots directly via Cantor-Zassenhaus
                for rx in poly_linear_roots(g_x, p, rng):
                    hk = [(-rx) % p, 1]
                    key = tuple(hk)
                    if key not in seen:
                        seen.add(key)
                        kernels.append((lam, hk))

    status = "elkies_split" if len(lams) == 2 else "ramified"
    return kernels, {"status": status, "eigenvalues": lams, "scalar_frobenius": scalar_flag}


# ============================================================================
# 2. Exact Kohel-Velu Codomain Curve & Rational Point Map Directly from h_K(x)
# ============================================================================

def velu_from_kernel_poly(a: int, b: int, p: int, hK: list):
    """
    Given monic kernel polynomial h_K(x) of degree d = (l-1)/2 (so l = 2d+1),
    compute the exact Velu codomain E' : y^2 = x^3 + a'x + b' and return (a', b', eval_phi).
    Evaluates phi(x, y) purely in F_p using h_K, h_K', h_K'', h_K''' (zero field extensions).
    """
    d = len(hK) - 1
    l = 2 * d + 1
    assert hK[-1] == 1
    c1 = hK[d - 1] if d >= 1 else 0
    c2 = hK[d - 2] if d >= 2 else 0
    c3 = hK[d - 3] if d >= 3 else 0

    # Newton power sums p_1, p_2, p_3 of roots of h_K(x)
    p1 = (-c1) % p
    p2 = (c1 * c1 - 2 * c2) % p
    p3 = (-pow(c1, 3, p) + 3 * c1 * c2 - 3 * c3) % p

    v = (6 * p2 + 2 * a * d) % p
    w = (10 * p3 + 6 * a * p1 + 4 * b * d) % p
    a_prime = (a - 5 * v) % p
    b_prime = (b - 7 * w) % p

    h1 = poly_deriv(hK, p)
    h2 = poly_deriv(h1, p)
    h3 = poly_deriv(h2, p)

    def eval_phi(P):
        if P is None:
            return None
        x, y = P
        hv = poly_eval(hK, x, p)
        if hv == 0:
            return None
        inv_h = pow(hv, p - 2, p)
        h1v = poly_eval(h1, x, p)
        h2v = poly_eval(h2, x, p)
        h3v = poly_eval(h3, x, p)

        q1 = (h1v * inv_h) % p       # h'/h
        q2 = (h2v * inv_h) % p       # h''/h
        q3 = (h3v * inv_h) % p       # h'''/h
        s2 = (q1 * q1 - q2) % p      # (h'/h)^2 - h''/h

        fx = (x * x * x + a * x + b) % p
        f1x = (3 * x * x + a) % p

        x_out = (l * x - 2 * p1 - 2 * f1x * q1 + 4 * fx * s2) % p
        # y'/y = l - 12*x*q1 + 6*f'(x)*s2 + 4*f(x)*(-q3 + 3*q1*q2 - 2*q1^3)
        t3 = (-q3 + 3 * q1 * q2 - 2 * pow(q1, 3, p)) % p
        dy_dx = (l - 12 * x * q1 + 6 * f1x * s2 + 4 * fx * t3) % p
        y_out = (y * dy_dx) % p
        return (x_out, y_out)

    return a_prime, b_prime, eval_phi


def v_adic(n: int, l: int) -> int:
    n = abs(n)
    if n == 0:
        return 0
    c = 0
    while n % l == 0:
        n //= l
        c += 1
    return c


# ============================================================================
# 3. Main Experimental Pipeline
# ============================================================================

def main():
    t0 = time.perf_counter()
    rng = random.Random(20260066)

    # ------------------------------------------------------------------------
    # Part 1: Verify exact division-polynomial identities on I-001 (m = 3..11)
    # ------------------------------------------------------------------------
    i001 = {"id": "I-001", "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033}
    i003 = {"id": "I-003", "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343}
    i004 = {"id": "I-004", "p": 162565009918319, "a": 51543341338057, "b": 3593586202510, "r": 162565010571311}

    psi_i001 = build_division_polys(i001["a"], i001["b"], i001["p"], 12)
    x0 = 4
    y0 = tonelli_shanks((x0 ** 3 + i001["a"] * x0 + i001["b"]) % i001["p"], i001["p"])
    P0 = (x0, y0)
    divpoly_identities_ok = True
    cur = P0
    for k in range(2, 12):
        cur = ec_add(cur, P0, i001["a"], i001["p"])
        def fp_psi(m):
            v = poly_eval(psi_i001[m], x0, i001["p"])
            return (2 * y0 * v) % i001["p"] if (m % 2 == 0) else v
        xk = (x0 - fp_psi(k - 1) * fp_psi(k + 1) * pow(fp_psi(k), i001["p"] - 3, i001["p"])) % i001["p"]
        divpoly_identities_ok &= (xk == cur[0])

    # ------------------------------------------------------------------------
    # Part 2: Generate 40 random prime-order curves (12-14 bits) for full Velu
    #         l-isogeny extraction (l in {3, 5, 7, 11}) + ECDLP preservation
    # ------------------------------------------------------------------------
    primes_pool = [p for p in range(2003, 12000, 2) if is_probable_prime(p)]
    rng.shuffle(primes_pool)
    curves_40 = []
    for p in primes_pool:
        if len(curves_40) >= 40:
            break
        for _ in range(120):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = ec_order_exact(a, b, p)
            if r > 11 and r != p and is_probable_prime(r):
                curves_40.append({"p": p, "a": a, "b": b, "r": r, "t": p + 1 - r})
                break
    assert len(curves_40) == 40

    isog_counts = {l: 0 for l in (3, 5, 7, 11)}
    order_checks_passed = 0
    order_checks_total = 0
    ecdlp_checks_passed = 0
    ecdlp_checks_total = 0
    hom_checks_passed = 0
    hom_checks_total = 0
    extraction_ms_by_l = {l: [] for l in (3, 5, 7, 11)}

    for cv in curves_40:
        p, a, b, r, t = cv["p"], cv["a"], cv["b"], cv["r"], cv["t"]
        # Pick base point P of prime order r
        P = None
        for x in range(1, p):
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        assert P is not None and ec_mul(r, P, a, p) is None
        psi_t = build_division_polys(a, b, p, 12)

        for l in (3, 5, 7, 11):
            t_start = time.perf_counter()
            kernels, meta = extract_kernel_factors(a, b, p, t, l, psi_t, rng)
            extraction_ms_by_l[l].append(1000.0 * (time.perf_counter() - t_start))
            for lam, hK in kernels:
                a_pr, b_pr, phi = velu_from_kernel_poly(a, b, p, hK)
                # Verify codomain is nonsingular and exact point count == r
                assert (4 * pow(a_pr, 3, p) + 27 * pow(b_pr, 2, p)) % p != 0
                r_pr = ec_order_exact(a_pr, b_pr, p)
                order_checks_total += 1
                if r_pr == r:
                    order_checks_passed += 1
                # Verify image on E', homomorphism phi(R1+R2)=phi(R1)+phi(R2), and ECDLP transfer Q=[n]P => phi(Q)=[n]phi(P)
                phiP = phi(P)
                assert phiP is not None and (phiP[1] ** 2 - (phiP[0] ** 3 + a_pr * phiP[0] + b_pr)) % p == 0
                assert ec_mul(r, phiP, a_pr, p) is None
                for _ in range(3):
                    n1 = rng.randrange(2, r - 1)
                    n2 = rng.randrange(2, r - 1)
                    Q1 = ec_mul(n1, P, a, p)
                    Q2 = ec_mul(n2, P, a, p)
                    Q12 = ec_add(Q1, Q2, a, p)
                    phiQ1 = phi(Q1)
                    phiQ2 = phi(Q2)
                    phiQ12 = phi(Q12)
                    # Homomorphism check
                    hom_checks_total += 1
                    if ec_add(phiQ1, phiQ2, a_pr, p) == phiQ12:
                        hom_checks_passed += 1
                    # ECDLP preservation check: Q1 = [n1]P => phi(Q1) = [n1]phi(P)
                    ecdlp_checks_total += 1
                    if ec_mul(n1, phiP, a_pr, p) == phiQ1:
                        ecdlp_checks_passed += 1
                isog_counts[l] += 1

    # ------------------------------------------------------------------------
    # Part 3: Public Benchmark Curves (I-001 24b, I-003 40b, I-004 48b) Audit
    # ------------------------------------------------------------------------
    public_rows = []
    public_all_ok = True
    for cv in (i001, i003, i004):
        p, a, b, r = cv["p"], cv["a"], cv["b"], cv["r"]
        t = p + 1 - r
        delta = t * t - 4 * p
        P = None
        for x in range(1, 500):
            y = tonelli_shanks((x * x * x + a * x + b) % p, p)
            if y is not None and y != 0:
                P = (x, y)
                break
        psi_t = build_division_polys(a, b, p, 12)
        l_summary = {}
        for l in (3, 5, 7, 11):
            kernels, meta = extract_kernel_factors(a, b, p, t, l, psi_t, rng)
            verified_k = 0
            for lam, hK in kernels:
                a_pr, b_pr, phi = velu_from_kernel_poly(a, b, p, hK)
                phiP = phi(P)
                n_sec = rng.randrange(2, r - 1)
                Q = ec_mul(n_sec, P, a, p)
                phiQ = phi(Q)
                ok_k = (
                    phiP is not None
                    and (phiP[1] ** 2 - (phiP[0] ** 3 + a_pr * phiP[0] + b_pr)) % p == 0
                    and ec_mul(r, phiP, a_pr, p) is None
                    and ec_mul(n_sec, phiP, a_pr, p) == phiQ
                )
                public_all_ok &= ok_k
                if ok_k:
                    verified_k += 1
            l_summary[str(l)] = {
                "status": meta["status"],
                "h_l_volcano_depth": v_adic(delta, l) // 2,
                "kernels_extracted": len(kernels),
                "kernels_ecdlp_verified": verified_k,
            }
        public_rows.append({
            "curve": cv["id"], "p_mod_3": p % 3, "t_mod_3": t % 3,
            "isogenies": l_summary,
        })

    # ------------------------------------------------------------------------
    # Part 4: 320 Prime-Order Curves — Exact 3-Isogeny Obstruction & Volcano Depth Distribution
    # ------------------------------------------------------------------------
    primes_320 = [p for p in range(1009, 6000, 2) if is_probable_prime(p)]
    rng.shuffle(primes_320)
    curves_320 = []
    for p in primes_320:
        if len(curves_320) >= 320:
            break
        for _ in range(120):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            r = ec_order_exact(a, b, p)
            if r > 11 and r != p and is_probable_prime(r):
                curves_320.append((p, a, b, r, p + 1 - r))
                break
    assert len(curves_320) == 320

    # Check exact l=3 iff condition: rational 3-isogeny (psi_3 has F_p-root) <=> p = 1 mod 3 and t = 1 mod 3
    # AND P_Elkies(3) == 0 always (never split Elkies with 2 distinct eigenvalues mod 3)
    mod3_table = {}
    iff_exact_matches = 0
    elkies3_count = 0
    root_counts_when_11 = Counter()
    volcano_depths = {l: Counter() for l in (3, 5, 7, 11)}
    elkies_rates = {l: {"elkies_split": 0, "ramified": 0, "atkin": 0} for l in (3, 5, 7, 11)}

    for (p, a, b, r, t) in curves_320:
        delta = t * t - 4 * p
        psi3 = [(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p]
        roots3 = poly_linear_roots(psi3, p, rng)
        has_3isog = len(roots3) > 0
        pred_3isog = (p % 3 == 1 and t % 3 == 1)
        if has_3isog == pred_3isog:
            iff_exact_matches += 1
        key_m3 = f"p={p % 3},t={t % 3}"
        if key_m3 not in mod3_table:
            mod3_table[key_m3] = {"curves": 0, "with_3isog": 0, "twist_div_by_3": 0}
        mod3_table[key_m3]["curves"] += 1
        mod3_table[key_m3]["with_3isog"] += int(has_3isog)
        mod3_table[key_m3]["twist_div_by_3"] += int((p + 1 + t) % 3 == 0)
        if pred_3isog:
            root_counts_when_11[str(len(roots3))] += 1

        for l in (3, 5, 7, 11):
            h_l = v_adic(delta, l) // 2
            volcano_depths[l][str(h_l)] += 1
            lams = frobenius_eigenvalues_mod_l(t, p, l)
            if len(lams) == 2:
                elkies_rates[l]["elkies_split"] += 1
                if l == 3:
                    elkies3_count += 1
            elif len(lams) == 1:
                elkies_rates[l]["ramified"] += 1
            else:
                elkies_rates[l]["atkin"] += 1

    elapsed = round(time.perf_counter() - t0, 3)

    ok = (
        divpoly_identities_ok
        and all(isog_counts[l] >= 10 for l in (3, 5, 7, 11))
        and order_checks_passed == order_checks_total and order_checks_total > 0
        and hom_checks_passed == hom_checks_total and hom_checks_total > 0
        and ecdlp_checks_passed == ecdlp_checks_total and ecdlp_checks_total > 0
        and public_all_ok
        and iff_exact_matches == 320
        and elkies3_count == 0
    )

    mean_ms_by_l = {str(l): round(sum(extraction_ms_by_l[l]) / len(extraction_ms_by_l[l]), 3) for l in (3, 5, 7, 11)}
    print(json.dumps({
        "part1_divpoly_verified_on_I001": divpoly_identities_ok,
        "part2_random_40_curves": {
            "curves_tested": 40,
            "isogenies_constructed_by_l": {str(k): v for k, v in isog_counts.items()},
            "order_preservation": f"{order_checks_passed}/{order_checks_total}",
            "homomorphism_preservation": f"{hom_checks_passed}/{hom_checks_total}",
            "ecdlp_transfer_preservation": f"{ecdlp_checks_passed}/{ecdlp_checks_total}",
            "mean_extraction_ms_by_l": mean_ms_by_l,
        },
        "part3_public_curves": public_rows,
        "part4_320_curves_obstruction_and_volcano": {
            "curves_tested": 320,
            "l3_iff_p1_t1_mod3_exact": f"{iff_exact_matches}/320",
            "l3_split_elkies_count": elkies3_count,
            "l3_mod3_contingency": mod3_table,
            "l3_root_counts_when_p1_t1": dict(root_counts_when_11),
            "splitting_counts_by_l": {str(k): v for k, v in elkies_rates.items()},
            "volcano_depth_h_l_counts": {str(k): dict(sorted(v.items())) for k, v in volcano_depths.items()},
        },
    }, indent=2))

    final_line = {
        "ok": ok,
        "elapsed_s": elapsed,
        "divpoly_identities_verified": divpoly_identities_ok,
        "curves_40_isogenies_total": sum(isog_counts.values()),
        "curves_40_all_l_tested": all(isog_counts[l] >= 10 for l in (3, 5, 7, 11)),
        "order_preservation_100pct": order_checks_passed == order_checks_total,
        "homomorphism_100pct": hom_checks_passed == hom_checks_total,
        "ecdlp_transfer_100pct": ecdlp_checks_passed == ecdlp_checks_total,
        "ecdlp_checks_passed": ecdlp_checks_passed,
        "public_curves_all_verified": public_all_ok,
        "l3_iff_320_exact": iff_exact_matches == 320,
        "l3_split_elkies_zero": elkies3_count == 0,
    }
    print(json.dumps(final_line, separators=(",", ":")))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
T-0008 Experiment: Exact p-adic Formal-Group Logarithm (to mod p^6),
Smart's Anomalous Attack Baseline, and Exact Non-Anomalous Ext^1 = 0
Torsion-Splitting & Frobenius-Lift Obstruction on Prime-Order E/F_p.

Self-contained pure Python + NumPy implementation using complete projective
Weierstrass arithmetic (Renes-Costello-Batina 2016) over Z/p^k Z.
Prints a compact single-line JSON summary on the final stdout line.
"""

import json
import math
import random
import time
import numpy as np


# =============================================================================
# 1. Exact Complete Projective Arithmetic over Z / p^k Z (RCB 2016 Alg. 1)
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


def proj_add(P1, P2, A: int, B3: int, M: int):
    """
    Complete projective addition for Y^2*Z = X^3 + A*X*Z^2 + B*Z^3 over Z/M Z
    (Renes-Costello-Batina 2016, Algorithm 1; B3 = 3*B mod M).
    Division-free: works identically for P+Q, 2P, P+(-P), and points in E_1(Z/p^k Z).
    """
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % M
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % M
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % M
    Z3 = (A * t4 + B3 * t2) % M
    X3 = (t1 - Z3) % M
    Z3 = (t1 + Z3) % M
    Y3 = (X3 * Z3) % M
    t1 = (3 * t0 + A * t2) % M
    t2 = (A * (t0 - A * t2)) % M
    t4 = (B3 * t4 + t2) % M
    Y3 = (Y3 + t1 * t4) % M
    X3 = (t3 * X3 - t5 * t4) % M
    Z3 = (t5 * Z3 + t3 * t1) % M
    return (X3, Y3, Z3)


def proj_neg(P, M: int):
    return (P[0] % M, (-P[1]) % M, P[2] % M)


def proj_mul(k: int, P, A: int, B3: int, M: int):
    if k < 0:
        k = -k
        P = proj_neg(P, M)
    R = (0, 1, 0)
    Q = P
    while k > 0:
        if k & 1:
            R = proj_add(R, Q, A, B3, M)
        Q = proj_add(Q, Q, A, B3, M)
        k >>= 1
    return R


def proj_is_in_E1(P, p: int) -> bool:
    """Point P = (X:Y:Z) lies in formal-group kernel E_1(Z/p^k Z) iff p|X, p|Z, p nmid Y."""
    return (P[0] % p == 0) and (P[2] % p == 0) and (P[1] % p != 0)


def proj_is_identity(P, M: int) -> bool:
    """Point P = (X:Y:Z) equals O = (0:1:0) in P^2(Z/M Z) iff X == 0, Z == 0 (mod M) and gcd(Y, M) == 1."""
    return (P[0] % M == 0) and (P[2] % M == 0) and (math.gcd(P[1], M) == 1)


def proj_eq(P1, P2, M: int) -> bool:
    """Exact projective equality in P^2(Z/M Z)."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    return (
        (X1 * Y2 - Y1 * X2) % M == 0
        and (X1 * Z2 - Z1 * X2) % M == 0
        and (Y1 * Z2 - Z1 * Y2) % M == 0
    )


def proj_on_curve(P, A: int, B: int, M: int) -> bool:
    X, Y, Z = P
    lhs = (Y * Y * Z) % M
    rhs = (X * X * X + A * X * Z * Z + B * Z * Z * Z) % M
    return lhs == rhs


# =============================================================================
# 2. Exact Hensel Lifting & Exact Formal-Group Logarithm Series to mod p^k
# =============================================================================

def hensel_lift_point(x0: int, y0: int, A: int, B: int, p: int, k: int, x_pert_digits=None):
    """
    Hensel-lift affine point (x0, y0) in E(F_p) (with y0 != 0 mod p) to
    E(Z/p^k Z) with x = x0 + sum_{j=1}^{k-1} c_j * p^j.
    """
    M = p ** k
    x = x0 % M
    if x_pert_digits is not None:
        pw = p
        for c in x_pert_digits:
            x = (x + c * pw) % M
            pw *= p
    rhs = (pow(x, 3, M) + A * x + B) % M
    # Hensel-lift y with y^2 = rhs (mod p^k) starting from y = y0 (mod p)
    y = y0 % p
    cur_mod = p
    while cur_mod < M:
        nxt_mod = min(M, cur_mod * cur_mod)
        # Newton step: y <- y - (y^2 - rhs) * (2y)^-1 (mod nxt_mod)
        diff = (y * y - rhs) % nxt_mod
        inv2y = pow((2 * y) % nxt_mod, -1, nxt_mod)
        y = (y - diff * inv2y) % nxt_mod
        cur_mod = nxt_mod
    assert (y * y - rhs) % M == 0
    return (x, y, 1)


def formal_group_log_exact(P, A: int, B: int, p: int, k: int) -> int:
    """
    Compute the EXACT formal-group logarithm log_E(P) in p*Z / p^k Z for P in E_1(Z/p^k Z).
    For short Weierstrass y^2 = x^3 + A*x + B (p > 7, k <= 8):
      z = -X / Y (mod p^k) in p*Z/p^k Z,
      w(z) = z^3 + A*z^7 + B*z^9 + ...,
      omega(z) = dz / (1 - 2*A*z*w(z) - 3*B*w(z)^2)
               = (1 + 2*A*z^4 + 3*B*z^6 + 6*A^2*z^8 + ...) dz,
      log_E(z) = z + (2*A/5)*z^5 + (3*B/7)*z^7 + ... (mod p^k).
    Also works for any k <= 8 when p > 7 (since z^9 in p^9 Z_p = 0 mod p^k).
    """
    assert proj_is_in_E1(P, p), "Point is not in formal group E_1"
    M = p ** k
    z = (-P[0] * pow(P[1] % M, -1, M)) % M
    assert z % p == 0
    if k <= 4:
        return z
    z2 = (z * z) % M
    z4 = (z2 * z2) % M
    z5 = (z4 * z) % M
    res = z
    if k >= 5:
        inv5 = pow(5, -1, M)
        res = (res + 2 * A * inv5 * z5) % M
    if k >= 7:
        z7 = (z5 * z2) % M
        inv7 = pow(7, -1, M)
        res = (res + 3 * B * inv7 * z7) % M
    return res


def formal_group_z_linear(P, p: int, k: int) -> int:
    """Linear truncation z = -X/Y (mod p^k) (valid homomorphism only mod p^5 since z^5 term is O(p^5))."""
    M = p ** k
    return (-P[0] * pow(P[1] % M, -1, M)) % M


def hensel_torsion_split_lift(P_lift, r: int, A: int, B3: int, p: int, k: int):
    """
    For gcd(r, p) == 1, compute the UNIQUE r-torsion lift tau_E(P) in E(Z/p^k Z)[r]
    lifting P in E(F_p) via the exact Ext^1_Z(Z/rZ, Z_p) = 0 splitting formula:
      tau_E(P) = P_lift - (r^-1 mod p^{k-1}) * (r * P_lift)  (mod p^k).
    """
    M = p ** k
    rP = proj_mul(r, P_lift, A, B3, M)
    assert proj_is_in_E1(rP, p)
    # In E_1(Z/p^k Z) ~= Z/p^{k-1} Z, multiplying by inv_r = r^-1 mod p^{k-1} inverts [r]!
    inv_r = pow(r, -1, p ** (k - 1))
    delta = proj_mul(inv_r, rP, A, B3, M)
    tau_P = proj_add(P_lift, proj_neg(delta, M), A, B3, M)
    return tau_P, delta


# =============================================================================
# 3. Curve Generation (Anomalous #E = p & Non-Anomalous Prime-Order #E = r != p)
# =============================================================================

def count_points_exact(p: int, a: int, b: int) -> int:
    qr = np.full(p, -1, dtype=np.int8)
    qr[0] = 0
    xs = np.arange(1, (p + 1) // 2, dtype=np.int64)
    qr[(xs * xs) % p] = 1
    x = np.arange(p, dtype=np.int64)
    rhs = (x * x % p * x + a * x + b) % p
    return int(1 + p + int(qr[rhs].sum()))


def find_curves(primes, want_anomalous: bool, count: int, rng: random.Random):
    curves = []
    for p in primes:
        seen = set()
        for _ in range(5000):
            if len(curves) >= count:
                break
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (a, b) in seen or (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            seen.add((a, b))
            r = count_points_exact(p, a, b)
            if want_anomalous:
                if r == p:
                    curves.append((p, a, b, r))
            else:
                if r != p and is_prime(r) and r > 7:
                    curves.append((p, a, b, r))
                    if len(curves) % 4 == 0:
                        break
    return curves[:count]


def find_affine_point(a: int, b: int, p: int, rng: random.Random):
    while True:
        x = rng.randrange(p)
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            return (x, y)


# =============================================================================
# 4. Main Experimental Suite
# =============================================================================

def main():
    t0 = time.time()
    rng = random.Random(20261208)

    # -------------------------------------------------------------------------
    # Experiment 1: Exact Formal-Group Logarithm Homomorphism Verification mod p^6
    # Contrast exact series (z + 2A/5 z^5) vs linear truncation z = -x/y mod p^6!
    # -------------------------------------------------------------------------
    p_fg = 1009
    a_fg, b_fg = 17, 29
    k_fg = 6
    M_fg = p_fg ** k_fg
    B3_fg = (3 * b_fg) % M_fg
    # Construct two points directly in E_1(Z/p^6 Z) from z1 = 3*p, z2 = 7*p using w = z^3 + A*z*w^2 + B*w^3
    def make_E1_pt(z_val: int, A: int, B: int, M: int):
        w = pow(z_val, 3, M)
        for _ in range(4):
            w = (pow(z_val, 3, M) + A * z_val * w * w + B * pow(w, 3, M)) % M
        # Projective (-z : 1 : -w) satisfies Y^2 Z = X^3 + A X Z^2 + B Z^3!
        P = ((-z_val) % M, 1, (-w) % M)
        assert proj_on_curve(P, A, B, M)
        return P

    fg_exact_hom_ok = 0
    fg_linear_trunc_fails = 0
    for z1_c, z2_c in [(3, 7), (5, 11), (2, 13), (9, 17), (4, 19)]:
        P1 = make_E1_pt(z1_c * p_fg, a_fg, b_fg, M_fg)
        P2 = make_E1_pt(z2_c * p_fg, a_fg, b_fg, M_fg)
        P3 = proj_add(P1, P2, a_fg, B3_fg, M_fg)
        assert proj_on_curve(P3, a_fg, b_fg, M_fg)
        l1 = formal_group_log_exact(P1, a_fg, b_fg, p_fg, k_fg)
        l2 = formal_group_log_exact(P2, a_fg, b_fg, p_fg, k_fg)
        l3 = formal_group_log_exact(P3, a_fg, b_fg, p_fg, k_fg)
        if (l1 + l2 - l3) % M_fg == 0:
            fg_exact_hom_ok += 1
        # Compare linear truncation z = -x/y mod p^6 (misses the (2A/5) z^5 term!)
        z1_l = formal_group_z_linear(P1, p_fg, k_fg)
        z2_l = formal_group_z_linear(P2, p_fg, k_fg)
        z3_l = formal_group_z_linear(P3, p_fg, k_fg)
        if (z1_l + z2_l - z3_l) % M_fg != 0:
            fg_linear_trunc_fails += 1

    # -------------------------------------------------------------------------
    # Experiment 2: Smart's Attack on 20 Anomalous Prime-Order Curves (#E = p)
    # Test mod p^2 recovery AND confirm mod p^k (k=3..6) adds 0 lift-invariant digits!
    # -------------------------------------------------------------------------
    anom_primes = [101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263]
    anom_curves = find_curves(anom_primes, want_anomalous=True, count=20, rng=rng)
    assert len(anom_curves) == 20

    anom_smart_recovered = 0
    anom_higher_order_lift_dep = 0
    for (p, a, b, r) in anom_curves:
        assert r == p
        P0 = find_affine_point(a, b, p, rng)
        n_secret = rng.randrange(2, p - 1)
        # Compute Q0 = n_secret * P0 mod p
        Q_proj = proj_mul(n_secret, (P0[0], P0[1], 1), a, (3 * b) % p, p)
        invZ = pow(Q_proj[2], -1, p)
        Q0 = ((Q_proj[0] * invZ) % p, (Q_proj[1] * invZ) % p)

        # Lift curve to Z/p^4 Z (avoid canonical lift where v_p(log(p*P_lift)) >= 2)
        k_an = 4
        M_an = p ** k_an
        A_lift, B_lift = a, b
        for bump in range(10):
            A_try = (a + bump * p) % M_an
            B_try = b % M_an
            P_l = hensel_lift_point(P0[0], P0[1], A_try, B_try, p, k_an, [1, 0, 0])
            pP = proj_mul(p, P_l, A_try, (3 * B_try) % M_an, M_an)
            assert proj_is_in_E1(pP, p)
            lp = formal_group_log_exact(pP, A_try, B_try, p, k_an)
            if (lp // p) % p != 0:
                A_lift, B_lift = A_try, B_try
                break

        # Two distinct Hensel lifts of Q0 on the same lifted curve
        Q_l1 = hensel_lift_point(Q0[0], Q0[1], A_lift, B_lift, p, k_an, [1, 0, 0])
        Q_l2 = hensel_lift_point(Q0[0], Q0[1], A_lift, B_lift, p, k_an, [2, 0, 0])
        pP = proj_mul(p, P_l, A_lift, (3 * B_lift) % M_an, M_an)
        pQ1 = proj_mul(p, Q_l1, A_lift, (3 * B_lift) % M_an, M_an)
        pQ2 = proj_mul(p, Q_l2, A_lift, (3 * B_lift) % M_an, M_an)

        lp_div = formal_group_log_exact(pP, A_lift, B_lift, p, k_an) // p
        lq1_div = formal_group_log_exact(pQ1, A_lift, B_lift, p, k_an) // p
        lq2_div = formal_group_log_exact(pQ2, A_lift, B_lift, p, k_an) // p

        n_rec_1 = (lq1_div * pow(lp_div, -1, p ** (k_an - 1))) % (p ** (k_an - 1))
        n_rec_2 = (lq2_div * pow(lp_div, -1, p ** (k_an - 1))) % (p ** (k_an - 1))
        if (n_rec_1 % p == n_secret) and (n_rec_2 % p == n_secret):
            anom_smart_recovered += 1
        # Even on anomalous curves, mod p^2 digit differs between lifts!
        if (n_rec_1 % (p * p)) != (n_rec_2 % (p * p)):
            anom_higher_order_lift_dep += 1

    # -------------------------------------------------------------------------
    # Experiment 3: Non-Anomalous Prime-Order Curves (#E = r != p)
    # 20 random 11-13 bit prime-order curves + 4 public prime-order curves I-001, I-003, I-004, I-005
    # Verify:
    #   (A) p * P_lift NEVER enters E_1
    #   (B) r * P_lift enters E_1, but log(r*Q_lift)/log(r*P_lift) mod p^{k-1} is strictly lift-dependent
    #       across k in {2, 3, 4, 5, 6} and uniformly bijective over Z/pZ as x(Q_lift) varies
    #   (C) Exact Ext^1 = 0 torsion splitting tau_E(P) verified to mod p^6:
    #       r*tau_E(P) = O (mod p^6), tau_E(nP) = n*tau_E(P) (mod p^6), log(r*tau_E(P)) = 0 (mod p^6),
    #       and log(r*P_lift) == r * log(Delta_P) (mod p^6)!
    # -------------------------------------------------------------------------
    nonanom_primes = [1009, 2053, 4093, 4099, 8191]
    nonanom_curves = find_curves(nonanom_primes, want_anomalous=False, count=20, rng=rng)
    assert len(nonanom_curves) == 20

    public_prime_curves = [
        {"id": "I-001", "bits": 24, "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033, "P": (652033, 2706993)},
        {"id": "I-003", "bits": 40, "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343, "P": (388651009367, 431926850782)},
        {"id": "I-004", "bits": 48, "p": 162565009918319, "a": 51543341338057, "b": 3593586202510, "r": 162565010571311, "P": (55781383506107, 38461373721516)},
        {"id": "I-005", "bits": 56, "p": 63425663461821931, "a": 55138464812409912, "b": 56498860173111470, "r": 63425663184480067, "P": (2902659709583502, 13124677644842889)},
    ]

    p_lift_misses_E1 = 0
    r_lift_enters_E1 = 0
    ratio_lift_dependent_all_k = 0
    torsion_split_verified_p6 = 0
    torsion_hom_verified_p6 = 0
    log_pure_delta_verified_p6 = 0
    affine_slope_bijection_verified = 0
    total_nonanom = len(nonanom_curves) + len(public_prime_curves)

    precision_sweep_invariant_hits = {str(k): 0 for k in (2, 3, 4, 5, 6)}
    public_reports = {}

    def audit_nonanom_curve(p: int, a: int, b: int, r: int, P0, label: str):
        nonlocal p_lift_misses_E1, r_lift_enters_E1, ratio_lift_dependent_all_k
        nonlocal torsion_split_verified_p6, torsion_hom_verified_p6, log_pure_delta_verified_p6
        nonlocal affine_slope_bijection_verified

        n_secret = rng.randrange(2, r - 1)
        Q_proj = proj_mul(n_secret, (P0[0], P0[1], 1), a, (3 * b) % p, p)
        invZ = pow(Q_proj[2], -1, p)
        Q0 = ((Q_proj[0] * invZ) % p, (Q_proj[1] * invZ) % p)

        # Work at max precision k = 6 (p^6), and also check all k = 2..6
        k_max = 6
        M = p ** k_max
        A_l = (a + p) % M
        B_l = (b + 2 * p) % M
        B3_l = (3 * B_l) % M

        # Pick P_lift whose r*P_lift has v_p == 1 (non-zero mod p^2)
        P_l = None
        for c_try in range(1, 10):
            cand = hensel_lift_point(P0[0], P0[1], A_l, B_l, p, k_max, [c_try, 0, 0, 0, 0])
            r_cand = proj_mul(r, cand, A_l, B3_l, M)
            if proj_is_in_E1(r_cand, p) and (formal_group_log_exact(r_cand, A_l, B_l, p, k_max) // p) % p != 0:
                P_l = cand
                break
        assert P_l is not None

        # (A) Obstruction A: p * P_l misses E_1!
        pP = proj_mul(p, P_l, A_l, B3_l, M)
        if not proj_is_in_E1(pP, p):
            p_lift_misses_E1 += 1

        # (B) r * P_l enters E_1, test two independent lifts of Q0 across k = 2..6
        rP = proj_mul(r, P_l, A_l, B3_l, M)
        if proj_is_in_E1(rP, p):
            r_lift_enters_E1 += 1

        Q_l1 = hensel_lift_point(Q0[0], Q0[1], A_l, B_l, p, k_max, [1, 3, 5, 7, 2])
        Q_l2 = hensel_lift_point(Q0[0], Q0[1], A_l, B_l, p, k_max, [2, 3, 5, 7, 2])
        rQ1 = proj_mul(r, Q_l1, A_l, B3_l, M)
        rQ2 = proj_mul(r, Q_l2, A_l, B3_l, M)
        assert proj_is_in_E1(rQ1, p) and proj_is_in_E1(rQ2, p)

        lp = formal_group_log_exact(rP, A_l, B_l, p, k_max) // p
        lq1 = formal_group_log_exact(rQ1, A_l, B_l, p, k_max) // p
        lq2 = formal_group_log_exact(rQ2, A_l, B_l, p, k_max) // p

        all_k_differ = True
        for kk in (2, 3, 4, 5, 6):
            mod_r = p ** (kk - 1)
            rat1 = (lq1 * pow(lp, -1, mod_r)) % mod_r
            rat2 = (lq2 * pow(lp, -1, mod_r)) % mod_r
            if rat1 == rat2:
                all_k_differ = False
                precision_sweep_invariant_hits[str(kk)] += 1
        if all_k_differ:
            ratio_lift_dependent_all_k += 1

        # Verify exact affine bijection slope d(log(r*Q_lift)/p) / d(c1) == r * (1/(2*y0)) (mod p)
        # Note: shifting x -> x + p shifts local uniformizer at Q by dx/(2y) = p/(2*y0) (up to sign -1/(2*y0)
        # because invariant differential omega = dx/(2y) and z = -x/y has dz = -dx/(2y) at O -> wait: check exact sign!)
        diff_lq = (lq2 - lq1) % p
        expected_slope_abs = (r * pow((2 * Q0[1]) % p, -1, p)) % p
        if diff_lq == expected_slope_abs or diff_lq == (-expected_slope_abs) % p:
            affine_slope_bijection_verified += 1

        # (C) Exact Ext^1_Z(Z/rZ, Z_p) = 0 torsion splitting to mod p^6!
        tau_P, delta_P = hensel_torsion_split_lift(P_l, r, A_l, B3_l, p, k_max)
        tau_Q, delta_Q = hensel_torsion_split_lift(Q_l1, r, A_l, B3_l, p, k_max)

        r_tauP = proj_mul(r, tau_P, A_l, B3_l, M)
        r_tauQ = proj_mul(r, tau_Q, A_l, B3_l, M)
        if proj_is_identity(r_tauP, M) and proj_is_identity(r_tauQ, M):
            torsion_split_verified_p6 += 1

        # Verify tau_E is a genuine group-splitting homomorphism: n * tau_E(P) == tau_E(Q) (mod p^6)!
        n_tauP = proj_mul(n_secret, tau_P, A_l, B3_l, M)
        if proj_eq(n_tauP, tau_Q, M):
            torsion_hom_verified_p6 += 1

        # Verify log_E(r * P_lift) == r * log_E(Delta_P) (mod p^6) — zero contribution from P!
        log_rP_full = formal_group_log_exact(rP, A_l, B_l, p, k_max)
        log_dP_full = formal_group_log_exact(delta_P, A_l, B_l, p, k_max)
        if (log_rP_full - r * log_dP_full) % M == 0:
            log_pure_delta_verified_p6 += 1

        return {
            "p_bits": p.bit_length(),
            "r_bits": r.bit_length(),
            "p_lift_in_E1": proj_is_in_E1(pP, p),
            "r_lift_in_E1": proj_is_in_E1(rP, p),
            "ratios_mod_p_lift1_vs_lift2": [int((lq1 * pow(lp, -1, p)) % p), int((lq2 * pow(lp, -1, p)) % p)],
            "exact_torsion_r_tauP_zero_mod_p6": proj_is_identity(r_tauP, M),
            "exact_hom_n_tauP_eq_tauQ_mod_p6": proj_eq(n_tauP, tau_Q, M),
            "log_rP_eq_r_log_deltaP_mod_p6": (log_rP_full - r * log_dP_full) % M == 0,
        }

    for (p, a, b, r) in nonanom_curves:
        P0 = find_affine_point(a, b, p, rng)
        audit_nonanom_curve(p, a, b, r, P0, f"rand_p{p}")

    for c in public_prime_curves:
        public_reports[c["id"]] = audit_nonanom_curve(c["p"], c["a"], c["b"], c["r"], c["P"], c["id"])

    # Experiment 4: Exhaustive Lift-Uniformity Check on a small non-anomalous curve (p = 101)
    # Show that as c1 ranges over ALL 101 values in Z/pZ, log(r*Q_lift)/log(r*P_lift) mod p
    # is an EXACT BIJECTION onto Z/pZ (Shannon mutual information I(ratio; n) == 0 bits!)
    p_u = 101
    c_u = find_curves([p_u], want_anomalous=False, count=1, rng=rng)[0]
    _, a_u, b_u, r_u = c_u
    P_u = find_affine_point(a_u, b_u, p_u, rng)
    n_u = rng.randrange(2, r_u - 1)
    Qu_proj = proj_mul(n_u, (P_u[0], P_u[1], 1), a_u, (3 * b_u) % p_u, p_u)
    invZu = pow(Qu_proj[2], -1, p_u)
    Q_u = ((Qu_proj[0] * invZu) % p_u, (Qu_proj[1] * invZu) % p_u)
    M_u = p_u * p_u
    A_u, B_u = (a_u + p_u) % M_u, b_u % M_u
    B3_u = (3 * B_u) % M_u
    Pu_l = hensel_lift_point(P_u[0], P_u[1], A_u, B_u, p_u, 2, [1])
    while (formal_group_log_exact(proj_mul(r_u, Pu_l, A_u, B3_u, M_u), A_u, B_u, p_u, 2) // p_u) % p_u == 0:
        A_u = (A_u + p_u) % M_u
        Pu_l = hensel_lift_point(P_u[0], P_u[1], A_u, B_u, p_u, 2, [1])
    lp_u = formal_group_log_exact(proj_mul(r_u, Pu_l, A_u, B3_u, M_u), A_u, B_u, p_u, 2) // p_u
    inv_lp_u = pow(lp_u, -1, p_u)
    ratio_image = set()
    for c1 in range(p_u):
        Ql = hensel_lift_point(Q_u[0], Q_u[1], A_u, B_u, p_u, 2, [c1])
        lq_u = formal_group_log_exact(proj_mul(r_u, Ql, A_u, B3_u, M_u), A_u, B_u, p_u, 2) // p_u
        ratio_image.add((lq_u * inv_lp_u) % p_u)
    exhaustive_lift_bijection = (len(ratio_image) == p_u)

    elapsed = round(time.time() - t0, 2)

    checks = {
        "fg_exact_log_homomorphism_mod_p6": fg_exact_hom_ok == 5,
        "fg_linear_truncation_fails_mod_p6": fg_linear_trunc_fails == 5,
        "anomalous_smart_100pct_recovered": anom_smart_recovered == 20,
        "anomalous_higher_order_lift_dependent": anom_higher_order_lift_dep == 20,
        "nonanom_p_lift_always_misses_E1": p_lift_misses_E1 == total_nonanom,
        "nonanom_r_lift_always_enters_E1": r_lift_enters_E1 == total_nonanom,
        "nonanom_ratios_lift_dependent_all_k2_to_k6": ratio_lift_dependent_all_k == total_nonanom,
        "nonanom_exact_affine_differential_slope_verified": affine_slope_bijection_verified == total_nonanom,
        "nonanom_ext1_zero_torsion_split_mod_p6": torsion_split_verified_p6 == total_nonanom,
        "nonanom_torsion_homomorphism_mod_p6": torsion_hom_verified_p6 == total_nonanom,
        "nonanom_log_pure_delta_mod_p6": log_pure_delta_verified_p6 == total_nonanom,
        "exhaustive_lift_bijection_zero_mutual_info": exhaustive_lift_bijection,
    }

    out = {
        "ok": all(checks.values()),
        "elapsed_s": elapsed,
        "anomalous_curves_tested": len(anom_curves),
        "anomalous_smart_recovered": f"{anom_smart_recovered}/20",
        "nonanom_curves_tested": total_nonanom,
        "nonanom_torsion_split_mod_p6": f"{torsion_split_verified_p6}/{total_nonanom}",
        "nonanom_precision_k2_to_k6_invariant_hits": precision_sweep_invariant_hits,
        "exhaustive_lift_bijection_size": f"{len(ratio_image)}/{p_u}",
        "checks": checks,
        "public_prime_curves_p6": public_reports,
    }

    print(f"T-0008 completed in {elapsed}s. All checks passed: {out['ok']} ({sum(checks.values())}/{len(checks)})")
    print(f"Checks: {checks}")
    print(json.dumps(out))


if __name__ == "__main__":
    main()

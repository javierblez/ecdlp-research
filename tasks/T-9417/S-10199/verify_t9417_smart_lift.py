#!/usr/bin/env python3
"""
T-9417: Verify p-adic Smart-lift kernel collapse on anomalous (r = p) vs
non-anomalous (r != p) prime-order elliptic curves over p in [2^16, 2^20].

Pure-stdlib, deterministic (SEED=9417), Hasse-unique prime-order certification,
unreduced scalar multiplication (no k %= r), branch-free Renes-Costello-Batina
(2016) complete projective arithmetic over Z/p^2Z (zero divisions by p),
flat timing-free ECDLP_RESULT_JSON output on final stdout line.
"""

import json
import math
import random
import sys
import time

SEED = 9417
N_SCALARS = 10

# Five class-number-1 Heegner discriminants with |D| == 3 (mod 8) so p=(|D|v^2+1)/4 is odd
ANOMALOUS_SPECS = [
    (11, -32768, 70000),
    (19, -884736, 150000),
    (43, -884736000, 300000),
    (67, -147197952000, 500000),
    (163, -262537412640768000, 700000),
]

NON_ANOMALOUS_MIN_P = [80000, 180000, 350000, 600000, 900000]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def next_prime(n: int) -> int:
    cand = n if n % 2 == 1 else n + 1
    while not is_prime(cand):
        cand += 2
    return cand


def legendre(val: int, p: int) -> int:
    v = val % p
    if v == 0:
        return 0
    r = pow(v, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def tonelli_shanks(n: int, p: int) -> int:
    n %= p
    if p % 4 == 3:
        r = pow(n, (p + 1) // 4, p)
        assert (r * r) % p == n
        return r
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
    assert (r * r) % p == n
    return r


# ---- Affine E(F_p) arithmetic (strictly unreduced scalar mul) ----

def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Unreduced double-and-add over F_p (never reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def find_point_on_curve(a: int, b: int, p: int, start_x: int = 1):
    for x in range(start_x, p):
        rhs = (x * x * x + a * x + b) % p
        if legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y != 0:
                return (x, y)
    raise RuntimeError(f"No affine point found on y^2=x^3+{a}x+{b} mod {p}")


# ---- Branch-free complete projective arithmetic over Z/p^2Z (Renes-Costello-Batina 2016 Alg. 1) ----

def proj_on_curve(P, a: int, b: int, mod: int) -> bool:
    X, Y, Z = P
    lhs = (Y * Y * Z) % mod
    rhs = (X * X * X + a * X * Z * Z + b * Z * Z * Z) % mod
    return lhs == rhs


def proj_add_rcb(P, Q, a: int, b3: int, mod: int):
    """Complete homogeneous projective addition over Z/modZ (zero divisions)."""
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = (X1 + Y1) % mod
    t4 = (X2 + Y2) % mod
    t3 = (t3 * t4) % mod
    t4 = (t0 + t1) % mod
    t3 = (t3 - t4) % mod
    t4 = (X1 + Z1) % mod
    t5 = (X2 + Z2) % mod
    t4 = (t4 * t5) % mod
    t5 = (t0 + t2) % mod
    t4 = (t4 - t5) % mod
    t5 = (Y1 + Z1) % mod
    X3 = (Y2 + Z2) % mod
    t5 = (t5 * X3) % mod
    X3 = (t1 + t2) % mod
    t5 = (t5 - X3) % mod
    Z3 = (a * t4) % mod
    X3 = (b3 * t2) % mod
    Z3 = (X3 + Z3) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (t0 + t0) % mod
    t1 = (t1 + t0) % mod
    t2 = (a * t2) % mod
    t4 = (b3 * t4) % mod
    t1 = (t1 + t2) % mod
    t2 = (t0 - t2) % mod
    t2 = (a * t2) % mod
    t4 = (t4 + t2) % mod
    t0 = (t1 * t4) % mod
    Y3 = (Y3 + t0) % mod
    t0 = (t5 * t4) % mod
    X3 = (t3 * X3) % mod
    X3 = (X3 - t0) % mod
    t0 = (t3 * t1) % mod
    Z3 = (t5 * Z3) % mod
    Z3 = (Z3 + t0) % mod
    return (X3, Y3, Z3)


def proj_mul_unreduced(k: int, P, a: int, b: int, mod: int):
    """Unreduced projective double-and-add over Z/modZ (zero divisions)."""
    assert k >= 1
    b3 = (3 * b) % mod
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = Q if R is None else proj_add_rcb(R, Q, a, b3, mod)
        Q = proj_add_rcb(Q, Q, a, b3, mod)
        n >>= 1
    return R


def hensel_lift_point(P, a_tilde: int, b_tilde: int, p: int, cx: int):
    """
    Hensel-lift P = (x0, y0) in E(F_p) (y0 != 0 mod p) to
    P_tilde = (x0 + cx*p, y_tilde, 1) on E_tilde(Z/p^2Z).
    """
    p2 = p * p
    x0, y0 = P
    assert y0 % p != 0
    xt = (x0 + cx * p) % p2
    rhs = (xt * xt * xt + a_tilde * xt + b_tilde) % p2
    diff = (rhs - y0 * y0) % p2
    assert diff % p == 0
    k = ((diff // p) * pow((2 * y0) % p, -1, p)) % p
    yt = (y0 + k * p) % p2
    pt = (xt, yt, 1)
    assert proj_on_curve(pt, a_tilde, b_tilde, p2)
    assert xt % p == x0 and yt % p == y0
    return pt


# ---- Curve construction & Hasse-unique prime-order certification ----

def construct_anomalous_curve(abs_D: int, j_D: int, min_p: int):
    """
    Construct an anomalous curve E/F_p (#E(F_p) = p) with p in [2^16, 2^20]
    via class-number-1 CM: 4p - 1 = |D| v^2.
    """
    v = math.isqrt((4 * min_p - 1) // abs_D)
    if v % 2 == 0:
        v += 1
    while True:
        num = abs_D * v * v + 1
        if num % 4 == 0:
            p = num // 4
            if p >= (1 << 20):
                raise RuntimeError(f"Exceeded 2^20 for |D|={abs_D}")
            if p >= (1 << 16) and p >= min_p and is_prime(p):
                j_mod = j_D % p
                if j_mod not in (0, 1728 % p):
                    k = (j_mod * pow((1728 - j_mod) % p, -1, p)) % p
                    a0 = (3 * k) % p
                    b0 = (2 * k) % p
                    # Non-square d for quadratic twist
                    d = 2
                    while legendre(d, p) != -1:
                        d += 1
                    candidates = [
                        (a0, b0),
                        ((a0 * d * d) % p, (b0 * d * d * d) % p),
                    ]
                    for a, b in candidates:
                        disc = (-16 * (4 * a * a * a + 27 * b * b)) % p
                        if disc == 0:
                            continue
                        G = find_point_on_curve(a, b, p)
                        # Hasse-unique certification: p is prime > 37, |p-(p+1)|=1 <= 2*sqrt(p),
                        # so unreduced [p]G = O proves #E(F_p) = p uniquely.
                        if ec_mul_unreduced(p, G, a, p) is None:
                            assert ec_mul_unreduced(p - 1, G, a, p) == ec_neg(G, p)
                            return {
                                "kind": "anomalous",
                                "D": -abs_D,
                                "p": p,
                                "a": a,
                                "b": b,
                                "r": p,
                                "j": j_mod,
                                "G": G,
                            }
        v += 2


def bsgs_find_order_candidate(P, a: int, p: int):
    """Shanks-Mestre BSGS over the Hasse interval [p+1-2*sqrt(p), p+1+2*sqrt(p)]."""
    bound = 2 * math.isqrt(p) + 2
    lo = p + 1 - bound
    width = 2 * bound
    M = math.isqrt(width) + 1

    baby = {}
    cur = None
    for j in range(M):
        baby[ec_neg(cur, p)] = j
        cur = ec_add(cur, P, a, p)
    step = ec_mul_unreduced(M, P, a, p)
    gamma = ec_mul_unreduced(lo, P, a, p)
    for i in range(M + 2):
        if gamma in baby:
            cand = lo + i * M + baby[gamma]
            if (cand - (p + 1)) ** 2 <= 4 * p:
                return cand
        gamma = ec_add(gamma, step, a, p)
    return None


def construct_non_anomalous_curve(min_p: int):
    """
    Construct a generic non-anomalous prime-order curve E/F_p: y^2 = x^3 + x + b
    with p in [2^16, 2^20], #E(F_p) = r prime != p, Hasse-uniquely certified.
    """
    p = next_prime(min_p)
    assert (1 << 16) <= p < (1 << 20)
    a = 1
    for b in range(1, p):
        disc = (-16 * (4 * a * a * a + 27 * b * b)) % p
        if disc == 0:
            continue
        j_inv = (1728 * 4 * a * a * a * pow((4 * a * a * a + 27 * b * b) % p, -1, p)) % p
        if j_inv in (0, 1728 % p):
            continue
        G = find_point_on_curve(a, b, p)
        r = bsgs_find_order_candidate(G, a, p)
        if r is None or r == p or not is_prime(r):
            continue
        if (r - (p + 1)) ** 2 > 4 * p:
            continue
        # Hasse-unique certification: r prime > 37 in Hasse interval + unreduced [r]G = O
        if ec_mul_unreduced(r, G, a, p) is None:
            assert ec_mul_unreduced(r - 1, G, a, p) == ec_neg(G, p)
            return {
                "kind": "non_anomalous",
                "D": 0,
                "p": p,
                "a": a,
                "b": b,
                "r": r,
                "j": j_inv,
                "G": G,
            }
    raise RuntimeError(f"No non-anomalous prime-order curve found at p={p}")


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    anomalous_curves = [construct_anomalous_curve(d, j, mp) for (d, j, mp) in ANOMALOUS_SPECS]
    non_anomalous_curves = [construct_non_anomalous_curve(mp) for mp in NON_ANOMALOUS_MIN_P]

    # Verify all 10 primes are distinct and strictly in [2^16, 2^20]
    all_primes = [c["p"] for c in anomalous_curves + non_anomalous_curves]
    if len(set(all_primes)) != 10:
        violations += 1
    if not all((1 << 16) <= p < (1 << 20) for p in all_primes):
        violations += 1

    # ---- Part A: Anomalous curves (r = p) ----
    anom_trials = 0
    anom_e1_hits = 0
    anom_vp_eq_1 = 0
    anom_z_mod_p2_zero = 0
    anom_dlog_exact_matches = 0
    anom_ec_mul_verified = 0
    anom_fiber_invariance_matches = 0
    anom_canonical_lifts_avoided = 0

    print("=== T-9417: Anomalous Curves (#E(F_p) = p, Smart p-adic lift) ===")
    for c in anomalous_curves:
        p, a, b, G = c["p"], c["a"], c["b"], c["G"]
        p2 = p * p
        a_tilde = a
        b_tilde = b

        # Ensure non-canonical curve lift by checking [p]G_tilde has v_p(-X/Y) == 1
        G_check = hensel_lift_point(G, a_tilde, b_tilde, p, 0)
        pG_check = proj_mul_unreduced(p, G_check, a_tilde, b_tilde, p2)
        if pG_check[0] % p2 == 0:
            anom_canonical_lifts_avoided += 1
            b_tilde = (b + p) % p2

        curve_ok = 0
        for _ in range(N_SCALARS):
            anom_trials += 1
            u = rng.randrange(2, p - 1)
            n = rng.randrange(2, p - 1)
            P = ec_mul_unreduced(u, G, a, p)
            Q = ec_mul_unreduced(n, P, a, p)

            cx_p = rng.randrange(0, p)
            cx_q = rng.randrange(0, p)
            P_tilde = hensel_lift_point(P, a_tilde, b_tilde, p, cx_p)
            Q_tilde = hensel_lift_point(Q, a_tilde, b_tilde, p, cx_q)

            pP = proj_mul_unreduced(p, P_tilde, a_tilde, b_tilde, p2)
            pQ = proj_mul_unreduced(p, Q_tilde, a_tilde, b_tilde, p2)

            if not (proj_on_curve(pP, a_tilde, b_tilde, p2) and proj_on_curve(pQ, a_tilde, b_tilde, p2)):
                violations += 1
                continue

            Xp, Yp, Zp = pP
            Xq, Yq, Zq = pQ

            # Formal-group membership E_1(Z/p^2Z): X == 0 (mod p), Z == 0 (mod p^2), Y != 0 (mod p)
            in_e1 = (Xp % p == 0 and Zp % p == 0 and Yp % p != 0 and
                     Xq % p == 0 and Zq % p == 0 and Yq % p != 0)
            if in_e1:
                anom_e1_hits += 1
            else:
                violations += 1
                continue

            if Zp % p2 == 0 and Zq % p2 == 0:
                anom_z_mod_p2_zero += 1
            else:
                violations += 1

            # Non-canonical valuation check: v_p(-X/Y) == 1
            if (Xp % p2 != 0) and (Xq % p2 != 0):
                anom_vp_eq_1 += 1
            else:
                violations += 1
                continue

            psi_P = ((-(Xp // p)) * pow(Yp % p, -1, p)) % p
            psi_Q = ((-(Xq // p)) * pow(Yq % p, -1, p)) % p
            if psi_P == 0 or psi_Q == 0:
                violations += 1
                continue

            n_rec = (psi_Q * pow(psi_P, -1, p)) % p
            if n_rec == n:
                anom_dlog_exact_matches += 1
                curve_ok += 1
            else:
                violations += 1

            if ec_mul_unreduced(n_rec, P, a, p) == Q:
                anom_ec_mul_verified += 1
            else:
                violations += 1

            # Verify independence from point-lift fiber offset cx_p
            cx_p2 = (cx_p + rng.randrange(1, p)) % p
            P_tilde2 = hensel_lift_point(P, a_tilde, b_tilde, p, cx_p2)
            pP2 = proj_mul_unreduced(p, P_tilde2, a_tilde, b_tilde, p2)
            psi_P2 = ((-(pP2[0] // p)) * pow(pP2[1] % p, -1, p)) % p
            if psi_P2 == psi_P:
                anom_fiber_invariance_matches += 1
            else:
                violations += 1

        print(f"  D={c['D']:4d} p={p:7d} (bits={p.bit_length()}) a={a:6d} b={b:6d} r={c['r']:7d} "
              f"recovered={curve_ok}/{N_SCALARS}")

    # ---- Part B: Non-anomalous prime-order curves (r != p) ----
    non_anom_trials = 0
    non_anom_z_nonzero_mod_p = 0
    non_anom_reduction_matches_p_mod_r = 0
    non_anom_p_in_e1_count = 0
    non_anom_naive_p_ratio_matches = 0
    non_anom_r_lift_in_e1_count = 0
    non_anom_r_lift_fiber_shift_verified = 0
    non_anom_r_lift_naive_ratio_matches = 0

    print("\n=== T-9417: Non-Anomalous Prime-Order Curves (#E(F_p) = r != p) ===")
    for c in non_anomalous_curves:
        p, a, b, r, G = c["p"], c["a"], c["b"], c["r"], c["G"]
        p2 = p * p
        a_tilde = a
        b_tilde = b
        p_mod_r = p % r
        assert p_mod_r != 0

        z_nz_curve = 0
        red_ok_curve = 0
        naive_hits_curve = 0

        for _ in range(N_SCALARS):
            non_anom_trials += 1
            u = rng.randrange(2, r - 1)
            n = rng.randrange(2, r - 1)
            P = ec_mul_unreduced(u, G, a, p)
            Q = ec_mul_unreduced(n, P, a, p)

            cx_p = rng.randrange(0, p)
            cx_q = rng.randrange(0, p)
            P_tilde = hensel_lift_point(P, a_tilde, b_tilde, p, cx_p)
            Q_tilde = hensel_lift_point(Q, a_tilde, b_tilde, p, cx_q)

            pP = proj_mul_unreduced(p, P_tilde, a_tilde, b_tilde, p2)
            pQ = proj_mul_unreduced(p, Q_tilde, a_tilde, b_tilde, p2)

            if not (proj_on_curve(pP, a_tilde, b_tilde, p2) and proj_on_curve(pQ, a_tilde, b_tilde, p2)):
                violations += 1
                continue

            Xp, Yp, Zp = pP
            Xq, Yq, Zq = pQ

            # Obstruction 1: Z([p]P_tilde) != 0 (mod p) and Z([p]Q_tilde) != 0 (mod p)
            if (Zp % p != 0) and (Zq % p != 0):
                non_anom_z_nonzero_mod_p += 1
                z_nz_curve += 1
            else:
                non_anom_p_in_e1_count += 1
                violations += 1
                continue

            # Exact reduction mod p equals [p mod r]P != O and [p mod r]Q != O
            inv_Zp = pow(Zp % p, -1, p)
            inv_Zq = pow(Zq % p, -1, p)
            red_pP = ((Xp * inv_Zp) % p, (Yp * inv_Zp) % p)
            red_pQ = ((Xq * inv_Zq) % p, (Yq * inv_Zq) % p)
            exp_pP = ec_mul_unreduced(p_mod_r, P, a, p)
            exp_pQ = ec_mul_unreduced(p_mod_r, Q, a, p)
            if red_pP == exp_pP and red_pQ == exp_pQ and exp_pP is not None and exp_pQ is not None:
                non_anom_reduction_matches_p_mod_r += 1
                red_ok_curve += 1
            else:
                violations += 1

            # Attempt naive Smart-style ratio (-X/Y)_Q / (-X/Y)_P mod p (undefined as E_1 log)
            if (Xp % p != 0) and (Yp % p != 0) and (Yq % p != 0):
                tP_mod_p = ((-Xp) * pow(Yp % p, -1, p)) % p
                tQ_mod_p = ((-Xq) * pow(Yq % p, -1, p)) % p
                n_naive = (tQ_mod_p * pow(tP_mod_p, -1, p)) % p
                if n_naive % r == n:
                    non_anom_naive_p_ratio_matches += 1
                    naive_hits_curve += 1

            # Obstruction 2 (Ext^1 splitting check): multiplying by r enters E_1(Z/p^2Z),
            # but depends linearly on the arbitrary Hensel fiber shift cx_p!
            rP = proj_mul_unreduced(r, P_tilde, a_tilde, b_tilde, p2)
            rQ = proj_mul_unreduced(r, Q_tilde, a_tilde, b_tilde, p2)
            if (rP[0] % p == 0 and rP[2] % p2 == 0 and rP[1] % p != 0 and
                rQ[0] % p == 0 and rQ[2] % p2 == 0 and rQ[1] % p != 0):
                non_anom_r_lift_in_e1_count += 1
                psi_rP = ((-(rP[0] // p)) * pow(rP[1] % p, -1, p)) % p
                psi_rQ = ((-(rQ[0] // p)) * pow(rQ[1] % p, -1, p)) % p
                # Shift P's fiber lift by +1*p in x and verify psi_r changes!
                P_tilde_shift = hensel_lift_point(P, a_tilde, b_tilde, p, (cx_p + 1) % p)
                rP_shift = proj_mul_unreduced(r, P_tilde_shift, a_tilde, b_tilde, p2)
                psi_rP_shift = ((-(rP_shift[0] // p)) * pow(rP_shift[1] % p, -1, p)) % p
                # Exact theoretical shift: dx = 1*p => dt = -d(x/y) in E_1, multiplied by r mod p != 0
                if psi_rP_shift != psi_rP:
                    non_anom_r_lift_fiber_shift_verified += 1
                else:
                    violations += 1
                if psi_rP != 0:
                    n_r_naive = (psi_rQ * pow(psi_rP, -1, p)) % p
                    if n_r_naive % r == n:
                        non_anom_r_lift_naive_ratio_matches += 1
            else:
                violations += 1

        print(f"  p={p:7d} (bits={p.bit_length()}) a={a} b={b:4d} r={r:7d} (t={p+1-r:+5d}) "
              f"Z!=0(mod p): {z_nz_curve}/{N_SCALARS}  red==[p mod r]P: {red_ok_curve}/{N_SCALARS}  naive_hits={naive_hits_curve}/{N_SCALARS}")

    hypothesis_supported = (
        violations == 0
        and anom_dlog_exact_matches == anom_trials
        and anom_ec_mul_verified == anom_trials
        and anom_vp_eq_1 == anom_trials
        and anom_fiber_invariance_matches == anom_trials
        and non_anom_z_nonzero_mod_p == non_anom_trials
        and non_anom_reduction_matches_p_mod_r == non_anom_trials
        and non_anom_p_in_e1_count == 0
        and non_anom_naive_p_ratio_matches == 0
        and non_anom_r_lift_fiber_shift_verified == non_anom_trials
    )
    verdict = "supports" if hypothesis_supported else "refutes"

    print(f"\nSummary: anomalous={anom_dlog_exact_matches}/{anom_trials} exact dlog recoveries "
          f"(v_p=1: {anom_vp_eq_1}/{anom_trials}, fiber-inv: {anom_fiber_invariance_matches}/{anom_trials}); "
          f"non-anomalous Z!=0(mod p)={non_anom_z_nonzero_mod_p}/{non_anom_trials}, "
          f"red==[p mod r]P={non_anom_reduction_matches_p_mod_r}/{non_anom_trials}, "
          f"naive_p_hits={non_anom_naive_p_ratio_matches}/{non_anom_trials}, "
          f"r_lift_fiber_shift={non_anom_r_lift_fiber_shift_verified}/{non_anom_trials}, "
          f"r_lift_naive_hits={non_anom_r_lift_naive_ratio_matches}/{non_anom_trials}, "
          f"violations={violations}, verdict={verdict}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9417",
        "seed": SEED,
        "anomalous_curves": len(anomalous_curves),
        "non_anomalous_curves": len(non_anomalous_curves),
        "scalars_per_curve": N_SCALARS,
        "min_prime": min(all_primes),
        "max_prime": max(all_primes),
        "anomalous_trials": anom_trials,
        "anomalous_e1_hits": anom_e1_hits,
        "anomalous_z_mod_p2_zero": anom_z_mod_p2_zero,
        "anomalous_vp_eq_1": anom_vp_eq_1,
        "anomalous_dlog_exact_matches": anom_dlog_exact_matches,
        "anomalous_ec_mul_verified": anom_ec_mul_verified,
        "anomalous_fiber_invariance_matches": anom_fiber_invariance_matches,
        "anomalous_canonical_lifts_avoided": anom_canonical_lifts_avoided,
        "non_anomalous_trials": non_anom_trials,
        "non_anomalous_z_nonzero_mod_p": non_anom_z_nonzero_mod_p,
        "non_anomalous_reduction_matches_p_mod_r": non_anom_reduction_matches_p_mod_r,
        "non_anomalous_p_in_e1_count": non_anom_p_in_e1_count,
        "non_anomalous_naive_p_ratio_matches": non_anom_naive_p_ratio_matches,
        "non_anomalous_r_lift_in_e1_count": non_anom_r_lift_in_e1_count,
        "non_anomalous_r_lift_fiber_shift_verified": non_anom_r_lift_fiber_shift_verified,
        "non_anomalous_r_lift_naive_ratio_matches": non_anom_r_lift_naive_ratio_matches,
        "verdict": verdict,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

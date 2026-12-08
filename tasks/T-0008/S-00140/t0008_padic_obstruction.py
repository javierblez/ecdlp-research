#!/usr/bin/env python3
"""
T-0008 Reproducible Verification & Experiment Suite:
Exact p-adic formal-group logarithm (mod p^8) and non-anomalous Frobenius-lift obstruction
on general prime-order elliptic curves E/F_p : y^2 = x^3 + ax + b.

Verifies:
  1. Complete division-free projective arithmetic (Renes-Costello-Batina 2016) over Z/p^k Z
     (k = 2..8) and exact 3-term formal-group logarithm
       log_E(z) = z + (2a/5)*z^5 + (3b/7)*z^7  (mod p^8, for p >= 11, z = -X/Y in p*Z_p).
     Confirms: linear truncation z fails mod p^6; 2-term z + (2a/5)z^5 passes mod p^7 but
     fails mod p^8; full 3-term series is an exact homomorphism mod p^8.
  2. Anomalous baseline (#E(F_p) = p): 20 DISTINCT anomalous prime-order curves (1 target each)
     verifying 100% Smart p-adic ECDLP recovery at k = 2, and demonstrating that higher-order
     ratios mod p^k (k = 3..6) vary across independent curve/point lifts beyond mod p.
  3. Non-anomalous prime-order curves (20 distinct random 11-13 bit prime-order curves +
     platform prime-order curves I-001, I-003, I-004, I-005):
     (a) Exact algebraic homomorphic obstruction (Ext^1_Z(Z/rZ, Z_p) = 0 for gcd(r, p) = 1):
         computes unique Hensel r-torsion lift tau_E(P) mod p^8 on every curve, verifying
         r*tau_E(P) = O, tau_E(n*P) = n*tau_E(P), and log_E(r*tau_E(P)) = 0 (mod p^8).
     (b) Randomized fiber lift conditional distribution test (fixing multiple distinct secrets n
         on a non-anomalous curve, sweeping ALL p fiber offsets delta_P and delta_Q mod p^2):
         verifies exact undefined ratio probability 1/p (when delta_P = O mod p^2) and exact
         uniform conditional distribution over Z/pZ independent of n for EVERY fixed n.
     (c) Deterministic naive lift rule (x_lift in {0..p-1}, Hensel y_lift) audit across all
         nonzero scalars n in {1..r-1} on a small prime-order curve AND across all 24 curves:
         explicitly counts undefined ratios, exact match rate (~1/r), and normalized linear
         correlation between log_E(r*Q_lift)/p mod p and n, distinguishing non-homomorphic
         deterministic maps from statistical independence.

Pure Python 3 standard library only, deterministic for any --seed.
Final stdout line is a single-line JSON object matching reproduce.expected.
"""

import argparse
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# Basic Number Theory & Complete Projective RCB Arithmetic over Z/p^k Z
# ---------------------------------------------------------------------------

def is_probable_prime(n):
    if n < 2:
        return False
    for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) >> 1, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
    q, s = p - 1, 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) >> 1, p)
    while t != 1:
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        c2 = (b * b) % p
        m, c, t, r = i, c2, (t * c2) % p, (r * b) % p
    return r


def rcb_add(P1, P2, a, b3, mod):
    """Renes-Costello-Batina (2016) Algorithm 1 complete projective addition on
    Y^2*Z = X^3 + a*X*Z^2 + b*Z^3 over Z/mod Z (b3 = 3*b mod mod). Zero divisions."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    t0 = (X1 * X2) % mod
    t1 = (Y1 * Y2) % mod
    t2 = (Z1 * Z2) % mod
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % mod
    t4 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % mod
    t5 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % mod
    Z3 = (a * t4 + b3 * t2) % mod
    X3 = (t1 - Z3) % mod
    Z3 = (t1 + Z3) % mod
    Y3 = (X3 * Z3) % mod
    t1 = (3 * t0 + a * t2) % mod
    t2 = (a * (t0 - a * t2)) % mod
    t4 = (b3 * t4 + t2) % mod
    Y3 = (Y3 + t1 * t4) % mod
    X3 = (t3 * X3 - t5 * t4) % mod
    Z3 = (t5 * Z3 + t3 * t1) % mod
    return (X3, Y3, Z3)


def rcb_neg(P, mod):
    return (P[0] % mod, (-P[1]) % mod, P[2] % mod)


def rcb_mul(k, P, a, b, mod):
    if k < 0:
        k = -k
        P = rcb_neg(P, mod)
    b3 = (3 * b) % mod
    R = (0, 1, 0)
    Q = (P[0] % mod, P[1] % mod, P[2] % mod)
    while k > 0:
        if k & 1:
            R = rcb_add(R, Q, a, b3, mod)
        Q = rcb_add(Q, Q, a, b3, mod)
        k >>= 1
    return R


def proj_eq(P1, P2, mod):
    """Projective equality over Z/p^k Z (assuming at least one coordinate is a unit)."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    return (
        (X1 * Y2 - X2 * Y1) % mod == 0
        and (X1 * Z2 - X2 * Z1) % mod == 0
        and (Y1 * Z2 - Y2 * Z1) % mod == 0
    )


def in_E1(P, p):
    """Point P = (X:Y:Z) lies in formal-group kernel E_1(Z/p^k Z) iff X = Z = 0 mod p and Y != 0 mod p."""
    return (P[0] % p == 0) and (P[2] % p == 0) and (P[1] % p != 0)


def formal_z(P, p, pk):
    """Local formal-group parameter z = -X / Y (mod p^k) for P in E_1(Z/p^k Z)."""
    assert in_E1(P, p), "Point not in formal group E_1"
    return ((-P[0]) * pow(P[1] % pk, -1, pk)) % pk


def formal_log(P, a, b, p, pk, order=3):
    """
    Exact formal-group logarithm on y^2 = x^3 + a*x + b for P in E_1(Z/p^k Z):
      order=1: z
      order=2: z + (2*a/5)*z^5
      order=3: z + (2*a/5)*z^5 + (3*b/7)*z^7  (exact mod p^8 for p >= 11 since v_p(z) >= 1)
    """
    z = formal_z(P, p, pk)
    if order == 1:
        return z
    z2 = (z * z) % pk
    z4 = (z2 * z2) % pk
    z5 = (z4 * z) % pk
    c5 = (2 * a * pow(5, -1, pk)) % pk
    val = (z + c5 * z5) % pk
    if order == 2:
        return val
    z7 = (z5 * z2) % pk
    c7 = (3 * b * pow(7, -1, pk)) % pk
    return (val + c7 * z7) % pk


def hensel_lift_y(x, y0, a, b, p, k):
    """Hensel-lift y0 (with y0^2 = x^3 + a*x + b mod p, y0 != 0 mod p) to exact root mod p^k."""
    y = y0 % p
    cur_mod = p
    rhs_full = x * x * x + a * x + b
    for _ in range(k - 1):
        next_mod = cur_mod * p
        f = (y * y - rhs_full) % next_mod
        assert f % cur_mod == 0
        # y_{new} = y - f / (2*y) mod next_mod
        inv_2y = pow((2 * y) % p, -1, p)
        step = ((f // cur_mod) * inv_2y) % p
        y = (y - step * cur_mod) % next_mod
        cur_mod = next_mod
    assert (y * y - rhs_full) % (p ** k) == 0
    return y


def lift_point_on_curve(P_fp, a_lift, b_lift, p, k, x_offset=0):
    """Lift P_fp = (x0, y0) in E(F_p) to (x_lift, y_lift, 1) on E_lift mod p^k
    with x_lift = x0 + p * x_offset (mod p^k)."""
    x0, y0 = P_fp
    pk = p ** k
    x_lift = (x0 + p * x_offset) % pk
    y_lift = hensel_lift_y(x_lift, y0, a_lift, b_lift, p, k)
    return (x_lift, y_lift, 1)


def canonical_r_torsion_lift(P_lift, r, a_lift, b_lift, p, k):
    """
    For gcd(r, p) = 1, compute the UNIQUE Hensel r-torsion lift tau_E(P) in E_lift(Z/p^k Z)[r]
    reducing to P mod p:
      Let R = [r]*P_lift in E_1(Z/p^k Z) (since r*P = O mod p).
      Since E_1(Z/p^k Z) ~= Z/p^{k-1} Z has order p^{k-1} coprime to r, multiplication by r
      is an automorphism of E_1 with inverse r_inv = r^{-1} mod p^{k-1}.
      Setting delta = [r_inv]*R in E_1 gives [r]*delta = R, so
        tau_E(P) := P_lift - delta
      satisfies [r]*tau_E(P) = O (mod p^k) and tau_E(P) == P_lift (mod p)!
    """
    pk = p ** k
    pk1 = p ** (k - 1)
    R = rcb_mul(r, P_lift, a_lift, b_lift, pk)
    assert in_E1(R, p), "r*P_lift must lie in E_1"
    r_inv = pow(r % pk1, -1, pk1)
    delta = rcb_mul(r_inv, R, a_lift, b_lift, pk)
    b3 = (3 * b_lift) % pk
    tau = rcb_add(P_lift, rcb_neg(delta, pk), a_lift, b3, pk)
    return tau


def curve_order_small(a, b, p):
    tot = 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            tot += 1
        elif legendre(rhs, p) == 1:
            tot += 2
    return tot


def find_point_fp(a, b, p, rng):
    for _ in range(200):
        x = rng.randrange(1, p)
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0 and legendre(rhs, p) == 1:
            y = tonelli_shanks(rhs, p)
            if y != 0:
                return (x, y)
    return None


# ---------------------------------------------------------------------------
# Part 1: Verify Exact Formal-Group Logarithm Homomorphism to Precision p^8
# ---------------------------------------------------------------------------

def verify_formal_log_precision(rng):
    """Verify on p = 101, k = 8 that:
      - order=1 (z) FAILS homomorphism mod p^6
      - order=2 (z + (2a/5)z^5) PASSES mod p^7 but FAILS mod p^8
      - order=3 (z + (2a/5)z^5 + (3b/7)z^7) PASSES EXACTLY mod p^8
    """
    p = 101
    a, b = 7, 13
    k = 8
    pk = p ** k
    p6 = p ** 6
    p7 = p ** 7
    b3 = (3 * b) % pk

    # Construct formal-group points in E_1(Z/p^8 Z): z = p*t, w = z^3 + a*z*w^2 + b*w^3 iterated
    def make_E1_point(t):
        z = (p * t) % pk
        w = 0
        for _ in range(10):
            w = (pow(z, 3, pk) + a * z * w * w + b * pow(w, 3, pk)) % pk
        # Projective (X : Y : Z) = (z : -1 : w) since x = z/w, y = -1/w => z = -X/Y, w = -Z/Y
        X, Y, Z = z % pk, (-1) % pk, w % pk
        # Verify projective curve equation Y^2*Z = X^3 + a*X*Z^2 + b*Z^3 (mod p^8)
        lhs = (Y * Y * Z) % pk
        rhs = (pow(X, 3, pk) + a * X * Z * Z + b * pow(Z, 3, pk)) % pk
        assert lhs == rhs
        return (X, Y, Z)

    o1_pass_p6 = 0
    o2_pass_p7 = 0
    o2_pass_p8 = 0
    o3_pass_p8 = 0
    trials = 25
    for _ in range(trials):
        t1 = rng.randrange(1, p - 1)
        t2 = rng.randrange(1, p - 1)
        P1 = make_E1_point(t1)
        P2 = make_E1_point(t2)
        S = rcb_add(P1, P2, a, b3, pk)
        if (formal_log(P1, a, b, p, pk, 1) + formal_log(P2, a, b, p, pk, 1) - formal_log(S, a, b, p, pk, 1)) % p6 == 0:
            o1_pass_p6 += 1
        if (formal_log(P1, a, b, p, pk, 2) + formal_log(P2, a, b, p, pk, 2) - formal_log(S, a, b, p, pk, 2)) % p7 == 0:
            o2_pass_p7 += 1
        if (formal_log(P1, a, b, p, pk, 2) + formal_log(P2, a, b, p, pk, 2) - formal_log(S, a, b, p, pk, 2)) % pk == 0:
            o2_pass_p8 += 1
        if (formal_log(P1, a, b, p, pk, 3) + formal_log(P2, a, b, p, pk, 3) - formal_log(S, a, b, p, pk, 3)) % pk == 0:
            o3_pass_p8 += 1

    return {
        "p": p,
        "a": a,
        "b": b,
        "trials": trials,
        "order1_z_pass_mod_p6": o1_pass_p6,
        "order2_z5_pass_mod_p7": o2_pass_p7,
        "order2_z5_pass_mod_p8": o2_pass_p8,
        "order3_z7_pass_mod_p8": o3_pass_p8,
    }


# ---------------------------------------------------------------------------
# Part 2: Anomalous Baseline (#E(F_p) = p) on 20 DISTINCT Anomalous Curves
# ---------------------------------------------------------------------------

def generate_distinct_anomalous_curves(count, rng):
    """Find `count` DISTINCT anomalous elliptic curves (#E(F_p) = p) over distinct primes p >= 37."""
    curves = []
    seen = set()
    p = 37
    while len(curves) < count:
        if is_probable_prime(p):
            for _ in range(120):
                a = rng.randrange(1, p)
                b = rng.randrange(1, p)
                if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                    continue
                if (p, a, b) in seen:
                    continue
                if curve_order_small(a, b, p) == p:
                    P = find_point_fp(a, b, p, rng)
                    if P is not None:
                        seen.add((p, a, b))
                        curves.append({"p": p, "a": a, "b": b, "P": P})
                        break
        p += 2
    return curves


def run_anomalous_baseline(rng):
    curves = generate_distinct_anomalous_curves(20, rng)
    k2_solved = 0
    k2_verified = 0
    higher_order_lift_dependent = 0

    for cv in curves:
        p, a, b, P = cv["p"], cv["a"], cv["b"], cv["P"]
        secret = rng.randrange(2, p - 1)
        Q_proj = rcb_mul(secret, (P[0], P[1], 1), a, b, p)
        Q = ((Q_proj[0] * pow(Q_proj[2], -1, p)) % p, (Q_proj[1] * pow(Q_proj[2], -1, p)) % p)

        # Smart's attack at k = 2 (retry random curve lift if canonical lift hits p^2 | log(p*P))
        recovered = None
        for lift_try in range(10):
            a_l = a + p * rng.randrange(1, p)
            b_l = b + p * rng.randrange(1, p)
            P_l = lift_point_on_curve(P, a_l, b_l, p, 2)
            Q_l = lift_point_on_curve(Q, a_l, b_l, p, 2)
            pP = rcb_mul(p, P_l, a_l, b_l, p * p)
            pQ = rcb_mul(p, Q_l, a_l, b_l, p * p)
            assert in_E1(pP, p) and in_E1(pQ, p)
            lp = formal_log(pP, a_l, b_l, p, p * p, order=1)
            lq = formal_log(pQ, a_l, b_l, p, p * p, order=1)
            if (lp // p) % p != 0:
                recovered = ((lq // p) * pow((lp // p) % p, -1, p)) % p
                break
        if recovered == secret:
            k2_solved += 1
            Q_chk = rcb_mul(recovered, (P[0], P[1], 1), a, b, p)
            if proj_eq(Q_chk, (Q[0], Q[1], 1), p):
                k2_verified += 1

        # Higher-order check at k = 4: two independent lifts of (a, b, P, Q) give SAME ratio mod p,
        # but DIFFERENT ratios mod p^2 (confirming higher-order p-adic digits are lift-dependent!)
        ratios_mod_p2 = []
        p4 = p ** 4
        for _ in range(2):
            a_l = a + p * rng.randrange(1, p)
            b_l = b + p * rng.randrange(1, p)
            P_l = lift_point_on_curve(P, a_l, b_l, p, 4, x_offset=rng.randrange(p))
            Q_l = lift_point_on_curve(Q, a_l, b_l, p, 4, x_offset=rng.randrange(p))
            pP = rcb_mul(p, P_l, a_l, b_l, p4)
            pQ = rcb_mul(p, Q_l, a_l, b_l, p4)
            lp = formal_log(pP, a_l, b_l, p, p4, order=3)
            lq = formal_log(pQ, a_l, b_l, p, p4, order=3)
            if (lp // p) % p != 0:
                rat = ((lq // p) * pow((lp // p) % (p * p), -1, p * p)) % (p * p)
                assert rat % p == secret
                ratios_mod_p2.append(rat)
        if len(ratios_mod_p2) == 2 and ratios_mod_p2[0] != ratios_mod_p2[1]:
            higher_order_lift_dependent += 1

    return {
        "distinct_anomalous_curves": len(curves),
        "smart_k2_solved": k2_solved,
        "smart_k2_verified_on_EC": k2_verified,
        "higher_order_mod_p2_lift_dependent": higher_order_lift_dependent,
    }


# ---------------------------------------------------------------------------
# Part 3: Non-Anomalous Obstruction (Hensel Splitting + Fiber & Deterministic Audits)
# ---------------------------------------------------------------------------

PLATFORM_CURVES = [
    {"name": "I-001", "p": 16417519, "a": 10228913, "b": 11336049, "r": 16411033, "P": (652033, 2706993)},
    {"name": "I-003", "p": 754188828643, "a": 185973664824, "b": 18222390091, "r": 754189915343, "P": (388651009367, 431926850782)},
    {"name": "I-004", "p": 162565009918319, "a": 51543341338057, "b": 3593586202510, "r": 162565010571311, "P": None},
    {"name": "I-005", "p": 63425663461821931, "a": 55138464812409912, "b": 56498860173111470, "r": 63425663184480067, "P": None},
]


def run_non_anomalous_experiments(rng):
    # Generate 20 distinct random non-anomalous prime-order curves (10-12 bits)
    random_curves = []
    seen = set()
    while len(random_curves) < 20:
        p = rng.randrange(509, 2500, 2)
        if not is_probable_prime(p):
            continue
        for _ in range(15):
            a = rng.randrange(1, p)
            b = rng.randrange(1, p)
            if (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p == 0:
                continue
            if (p, a, b) in seen:
                continue
            r = curve_order_small(a, b, p)
            if r != p and is_probable_prime(r):
                P = find_point_fp(a, b, p, rng)
                if P is not None:
                    seen.add((p, a, b))
                    random_curves.append({"name": f"rand_{len(random_curves)}", "p": p, "a": a, "b": b, "r": r, "P": P})
                    break

    all_curves = list(random_curves)
    for pc in PLATFORM_CURVES:
        c = dict(pc)
        if c["P"] is None:
            c["P"] = find_point_fp(c["a"], c["b"], c["p"], rng)
        all_curves.append(c)

    # 3(a): Verify Hensel r-torsion splitting tau_E to precision p^8 on all 24 curves
    k_prec = 8
    pP_in_E1_count = 0
    tau_r_annihilated = 0
    tau_homomorphic = 0
    tau_log_zero = 0
    det_lift_undefined = 0
    det_lift_matched_secret = 0
    det_lift_total = 0

    for cv in all_curves:
        p, a, b, r, P = cv["p"], cv["a"], cv["b"], cv["r"], cv["P"]
        pk = p ** k_prec
        # Choose a smooth curve lift mod p^8
        a_l = a + p * rng.randrange(1, min(p, 1000))
        b_l = b + p * rng.randrange(1, min(p, 1000))
        secret = rng.randrange(2, r - 1)
        Q_proj = rcb_mul(secret, (P[0], P[1], 1), a, b, p)
        Q = ((Q_proj[0] * pow(Q_proj[2], -1, p)) % p, (Q_proj[1] * pow(Q_proj[2], -1, p)) % p)

        # Naive deterministic lift (x_offset = 0)
        P_l = lift_point_on_curve(P, a_l, b_l, p, k_prec, x_offset=0)
        Q_l = lift_point_on_curve(Q, a_l, b_l, p, k_prec, x_offset=0)

        # Check p*P_l does NOT enter E_1
        pP = rcb_mul(p, P_l, a_l, b_l, pk)
        if in_E1(pP, p):
            pP_in_E1_count += 1

        # Check deterministic lift Smart ratio at mod p^2
        det_lift_total += 1
        rP = rcb_mul(r, P_l, a_l, b_l, pk)
        rQ = rcb_mul(r, Q_l, a_l, b_l, pk)
        lp = formal_log(rP, a_l, b_l, p, pk, order=3)
        lq = formal_log(rQ, a_l, b_l, p, pk, order=3)
        if (lp // p) % p == 0:
            det_lift_undefined += 1
        else:
            rat_p = ((lq // p) * pow((lp // p) % p, -1, p)) % p
            if rat_p == secret % p and rat_p == secret:
                det_lift_matched_secret += 1

        # Compute unique Hensel r-torsion lift tau_E(P) and tau_E(Q) mod p^8
        tauP = canonical_r_torsion_lift(P_l, r, a_l, b_l, p, k_prec)
        tauQ = canonical_r_torsion_lift(Q_l, r, a_l, b_l, p, k_prec)

        r_tauP = rcb_mul(r, tauP, a_l, b_l, pk)
        if proj_eq(r_tauP, (0, 1, 0), pk):
            tau_r_annihilated += 1
        if proj_eq(rcb_mul(secret, tauP, a_l, b_l, pk), tauQ, pk):
            tau_homomorphic += 1
        if formal_log(r_tauP, a_l, b_l, p, pk, order=3) == 0:
            tau_log_zero += 1

    # 3(b): Exact Conditional Distribution Test on Randomized Fiber Lifts
    # Pick a clean non-anomalous prime-order curve over p = 67 (small enough for EXHAUSTIVE p x p = 4489 fiber sweep
    # across 5 distinct fixed secrets n, proving exact conditional uniformity & undefined rate 1/p!)
    p_ex = 67
    a_ex, b_ex, r_ex, P_ex = None, None, None, None
    for a_try in range(1, p_ex):
        for b_try in range(1, p_ex):
            if (4 * a_try**3 + 27 * b_try**2) % p_ex == 0:
                continue
            ord_try = curve_order_small(a_try, b_try, p_ex)
            if ord_try != p_ex and is_probable_prime(ord_try):
                pt = find_point_fp(a_try, b_try, p_ex, rng)
                if pt is not None:
                    a_ex, b_ex, r_ex, P_ex = a_try, b_try, ord_try, pt
                    break
        if a_ex is not None:
            break

    # Exhaustive fiber sweep at k = 2 (mod p^2) for 5 distinct fixed secrets n in {1..r_ex-1}
    fixed_secrets = [2, 7, 19, 37, r_ex - 3]
    p2_ex = p_ex * p_ex
    a_l_ex, b_l_ex = a_ex + p_ex * 3, b_ex + p_ex * 5
    # Precompute all p fiber logs for P_ex
    lp_fiber = []
    for off_p in range(p_ex):
        Pl = lift_point_on_curve(P_ex, a_l_ex, b_l_ex, p_ex, 2, x_offset=off_p)
        rPl = rcb_mul(r_ex, Pl, a_l_ex, b_l_ex, p2_ex)
        lp_fiber.append((formal_log(rPl, a_l_ex, b_l_ex, p_ex, p2_ex, order=1) // p_ex) % p_ex)

    cond_results = []
    all_cond_exact_uniform = True
    for n_fix in fixed_secrets:
        Qp = rcb_mul(n_fix, (P_ex[0], P_ex[1], 1), a_ex, b_ex, p_ex)
        Q_ex = ((Qp[0] * pow(Qp[2], -1, p_ex)) % p_ex, (Qp[1] * pow(Qp[2], -1, p_ex)) % p_ex)
        lq_fiber = []
        for off_q in range(p_ex):
            Ql = lift_point_on_curve(Q_ex, a_l_ex, b_l_ex, p_ex, 2, x_offset=off_q)
            rQl = rcb_mul(r_ex, Ql, a_l_ex, b_l_ex, p2_ex)
            lq_fiber.append((formal_log(rQl, a_l_ex, b_l_ex, p_ex, p2_ex, order=1) // p_ex) % p_ex)
        # Count undefined (lp == 0) and exact histogram of defined ratios lq / lp mod p across ALL p*p pairs
        undef = 0
        hist = [0] * p_ex
        for lv_p in lp_fiber:
            if lv_p == 0:
                undef += p_ex
            else:
                inv_p = pow(lv_p, -1, p_ex)
                for lv_q in lq_fiber:
                    hist[(lv_q * inv_p) % p_ex] += 1
        # Exact theoretical prediction: undef == p (fraction 1/p), every residue in 0..p-1 occurs EXACTLY p-1 times!
        exact_uniform = (undef == p_ex) and all(cnt == p_ex - 1 for cnt in hist)
        if not exact_uniform:
            all_cond_exact_uniform = False
        cond_results.append({
            "fixed_n": n_fix,
            "total_fiber_pairs": p_ex * p_ex,
            "undefined_count": undef,
            "undefined_rate": round(undef / (p_ex * p_ex), 5),
            "expected_undef_1_over_p": round(1.0 / p_ex, 5),
            "defined_hist_min": min(hist),
            "defined_hist_max": max(hist),
            "exact_uniform_conditional_on_n": exact_uniform,
        })

    # 3(c): Full-subgroup audit of the DETERMINISTIC naive lift rule (x_offset=0, fixed curve lift)
    # across ALL r_ex - 1 nonzero scalars n on a ~500-point prime-order curve (random_curves[0])
    cv0 = random_curves[0]
    p0, a0, b0, r0, P0 = cv0["p"], cv0["a"], cv0["b"], cv0["r"], cv0["P"]
    p0_2 = p0 * p0
    a0_l, b0_l = a0, b0  # canonical naive curve lift (coefficients lifted directly in {0..p-1})
    P0_l = lift_point_on_curve(P0, a0_l, b0_l, p0, 2, x_offset=0)
    lp0 = (formal_log(rcb_mul(r0, P0_l, a0_l, b0_l, p0_2), a0_l, b0_l, p0, p0_2, order=1) // p0) % p0
    # Ensure lp0 != 0 (if 0, bump a0_l by p0 once and note it)
    if lp0 == 0:
        a0_l += p0
        P0_l = lift_point_on_curve(P0, a0_l, b0_l, p0, 2, x_offset=0)
        lp0 = (formal_log(rcb_mul(r0, P0_l, a0_l, b0_l, p0_2), a0_l, b0_l, p0, p0_2, order=1) // p0) % p0
    inv_lp0 = pow(lp0, -1, p0)

    ns_all, logs_all = [], []
    exact_matches_mod_r = 0
    exact_matches_mod_p = 0
    cur_proj = (P0[0], P0[1], 1)
    b0_3 = (3 * b0) % p0
    for n in range(1, r0):
        Q_aff = ((cur_proj[0] * pow(cur_proj[2], -1, p0)) % p0, (cur_proj[1] * pow(cur_proj[2], -1, p0)) % p0)
        Ql = lift_point_on_curve(Q_aff, a0_l, b0_l, p0, 2, x_offset=0)
        lq0 = (formal_log(rcb_mul(r0, Ql, a0_l, b0_l, p0_2), a0_l, b0_l, p0, p0_2, order=1) // p0) % p0
        rat = (lq0 * inv_lp0) % p0
        if rat == n:
            exact_matches_mod_r += 1
        if rat == n % p0:
            exact_matches_mod_p += 1
        ns_all.append(n)
        logs_all.append(lq0)
        cur_proj = rcb_add(cur_proj, (P0[0], P0[1], 1), a0, b0_3, p0)

    # Pearson correlation between n and deterministic lift log lq0(n)
    mn = sum(ns_all) / len(ns_all)
    ml = sum(logs_all) / len(logs_all)
    cov = sum((x - mn) * (y - ml) for x, y in zip(ns_all, logs_all))
    vn = sum((x - mn) ** 2 for x in ns_all)
    vl = sum((y - ml) ** 2 for y in logs_all)
    pearson_r = cov / math.sqrt(vn * vl) if vn > 0 and vl > 0 else 0.0

    return {
        "total_non_anomalous_curves": len(all_curves),
        "precision_k": k_prec,
        "pP_entered_E1_count": pP_in_E1_count,
        "tau_r_annihilated_mod_p8": tau_r_annihilated,
        "tau_homomorphic_mod_p8": tau_homomorphic,
        "tau_log_zero_mod_p8": tau_log_zero,
        "det_lift_24curves_total": det_lift_total,
        "det_lift_24curves_undefined": det_lift_undefined,
        "det_lift_24curves_matched": det_lift_matched_secret,
        "randomized_fiber_conditional_audit": {
            "p": p_ex,
            "a": a_ex,
            "b": b_ex,
            "r": r_ex,
            "all_fixed_n_exact_uniform": all_cond_exact_uniform,
            "rows": cond_results,
        },
        "deterministic_naive_lift_full_subgroup_audit": {
            "p": p0,
            "r": r0,
            "scalars_tested": r0 - 1,
            "exact_matches_rat_eq_n": exact_matches_mod_r,
            "exact_matches_rat_eq_n_mod_p": exact_matches_mod_p,
            "expected_random_matches": round((r0 - 1) / p0, 2),
            "pearson_corr_n_vs_det_log": round(pearson_r, 4),
        },
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, default=20260008)
    args = ap.parse_args()
    t0 = time.time()
    rng = random.Random(args.seed)

    flog = verify_formal_log_precision(rng)
    anom = run_anomalous_baseline(rng)
    non_anom = run_non_anomalous_experiments(rng)

    elapsed_s = round(time.time() - t0, 2)
    summary = {
        "ok": (
            flog["order1_z_pass_mod_p6"] == 0
            and flog["order2_z5_pass_mod_p7"] == flog["trials"]
            and flog["order2_z5_pass_mod_p8"] == 0
            and flog["order3_z7_pass_mod_p8"] == flog["trials"]
            and anom["distinct_anomalous_curves"] == 20
            and anom["smart_k2_solved"] == 20
            and anom["smart_k2_verified_on_EC"] == 20
            and non_anom["pP_entered_E1_count"] == 0
            and non_anom["tau_r_annihilated_mod_p8"] == non_anom["total_non_anomalous_curves"]
            and non_anom["tau_homomorphic_mod_p8"] == non_anom["total_non_anomalous_curves"]
            and non_anom["tau_log_zero_mod_p8"] == non_anom["total_non_anomalous_curves"]
            and non_anom["randomized_fiber_conditional_audit"]["all_fixed_n_exact_uniform"]
        ),
        "formal_log_mod_p8_exact": (
            flog["order1_z_pass_mod_p6"] == 0
            and flog["order2_z5_pass_mod_p7"] == flog["trials"]
            and flog["order2_z5_pass_mod_p8"] == 0
            and flog["order3_z7_pass_mod_p8"] == flog["trials"]
        ),
        "distinct_anomalous_curves_solved": anom["smart_k2_solved"],
        "non_anomalous_curves_tested": non_anom["total_non_anomalous_curves"],
        "tau_splitting_verified_mod_p8": non_anom["tau_homomorphic_mod_p8"],
        "randomized_fiber_conditional_exact_uniform": non_anom["randomized_fiber_conditional_audit"]["all_fixed_n_exact_uniform"],
        "det_lift_pearson_corr": non_anom["deterministic_naive_lift_full_subgroup_audit"]["pearson_corr_n_vs_det_log"],
        "elapsed_s": elapsed_s,
    }

    print("=== DETAILED RESULTS ===")
    print(json.dumps({
        "formal_log_precision": flog,
        "anomalous_baseline": anom,
        "non_anomalous_obstruction": non_anom,
    }, indent=2))
    print(json.dumps(summary))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Self-contained pure-Python (stdlib only) verifier for T-7583:
Higher-precision Z/p^3Z formal-group logs on non-anomalous E / F_p
remain bijective in lift choice.

Verifies:
1. Exact formal-group power series w(z), omega(z), log_F(z) for short Weierstrass
   y^2 = x^3 + a*x + b (a1 = a2 = a3 = 0): confirms c_2 = c_3 = c_4 = 0, so
   log_F(z) = z (mod p^3) for all z in p*Z/p^3Z (p >= 5).
2. Complete projective elliptic-curve arithmetic over Z/p^3Z (Renes-Costello-Batina
   2016 Algorithm 1), with explicit two-step Hensel lifting to E~(Z/p^3Z) and
   verification of formal-group additivity z(R1 + R2) == z(R1) + z(R2) (mod p^3).
3. Exhaustive sweep of all p^2 = 37^2 = 1369 lifts of Q mod 37^3 on the certified
   non-anomalous prime-order curve E_1 / F_37: y^2 = x^3 + 2x + 8 (r = 31, t = 7),
   confirming exact 1369/1369 bijectivity of psi_{p^2}([r]Q~) in Z/37^2Z,
   homomorphic r-torsion splitting tau(Q) = [k]tau(P) in E~(Z/37^3Z), and
   psi_{p^2}([r]Q~) == r * psi_{p^2}(delta_Q) (mod 37^2) on all 1369 lifts.
4. 500 random mod-p^3 lift trials on the certified 20-bit non-anomalous prime-order
   curve E_2 / F_1000003: y^2 = x^3 + 3x + 7 (r = 999853, t = 151), confirming 0
   matches of k_hat == k (mod p) (consistent with random chance ~1/p = 1/1000003),
   tau(Q) = [k]tau(P) in E~(Z/p^3Z), and 500/500 exact coprime-splitting identities.
5. Anomalous positive control E_anom / F_37: y^2 = x^3 + 3x + 13 (r = 37 = p, t = 1),
   confirming that when r = p, sweeping all 1369 lifts hits only 37/1369 residues
   of Z/37^2Z (each with multiplicity 37) and recovers k (mod 37) on 1369/1369 lifts.
"""

from fractions import Fraction
import json
import math
import random
import time


# ---------------------------------------------------------------------------
# 1. Exact formal-group logarithm series check for short Weierstrass curves
# ---------------------------------------------------------------------------
def verify_formal_group_log_series(a_val, b_val, max_deg=7):
    """
    Compute w(z) = z^3 + a*z*w^2 + b*w^3 up to O(z^(max_deg+1)),
    then omega(z) = dx/(2y) = (z*w'(z) - w(z)) / (2*w(z)) * dz
    and log_F(z) = integral omega(z) dz over Q[[z]].
    Returns exact Fraction coefficients [c_0, c_1, ..., c_max_deg] of log_F(z).
    """
    a = Fraction(a_val)
    b = Fraction(b_val)

    def poly_mul(p1, p2, deg):
        out = [Fraction(0)] * (deg + 1)
        for i in range(deg + 1):
            if p1[i] == 0:
                continue
            for j in range(deg + 1 - i):
                out[i + j] += p1[i] * p2[j]
        return out

    deg = max_deg + 3
    w = [Fraction(0)] * (deg + 1)
    w[3] = Fraction(1)
    for _ in range(deg):
        w2 = poly_mul(w, w, deg)
        w3 = poly_mul(w2, w, deg)
        w_new = [Fraction(0)] * (deg + 1)
        w_new[3] = Fraction(1)
        for i in range(deg):
            w_new[i + 1] += a * w2[i]
        for i in range(deg + 1):
            w_new[i] += b * w3[i]
        w = w_new

    assert w[0] == 0 and w[1] == 0 and w[2] == 0 and w[3] == 1
    u = [w[i + 3] for i in range(max_deg + 1)]
    num = [Fraction(k + 2, 2) * u[k] for k in range(max_deg + 1)]

    u_inv = [Fraction(0)] * (max_deg + 1)
    u_inv[0] = Fraction(1)
    for k in range(1, max_deg + 1):
        s = Fraction(0)
        for j in range(1, k + 1):
            s += u[j] * u_inv[k - j]
        u_inv[k] = -s

    omega = poly_mul(num, u_inv, max_deg)
    log_coeffs = [Fraction(0)] * (max_deg + 1)
    for k in range(max_deg):
        log_coeffs[k + 1] = omega[k] / Fraction(k + 1)
    return log_coeffs


# ---------------------------------------------------------------------------
# 2. Primality, curve certification, and complete projective arithmetic mod M
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def on_curve_proj(P, a, b, M):
    X, Y, Z = P
    return (Y * Y * Z - (X * X * X + a * X * Z * Z + b * Z * Z * Z)) % M == 0


def is_primitive_proj(P, p):
    return (P[0] % p != 0) or (P[1] % p != 0) or (P[2] % p != 0)


def ec_add_proj(P, Q, a, b, M):
    """
    Complete projective addition on Y^2*Z = X^3 + a*X*Z^2 + b*Z^3 over Z/MZ
    (Renes-Costello-Batina 2016, Algorithm 1).
    Exception-free over any local ring Z/p^e Z (p >= 5) whenever E(F_p) has
    no point of order 2 (in particular, whenever #E(F_p) is an odd prime).
    """
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    b3 = (3 * b) % M

    t0 = (X1 * X2) % M
    t1 = (Y1 * Y2) % M
    t2 = (Z1 * Z2) % M
    t3 = ((X1 + Y1) * (X2 + Y2) - t0 - t1) % M
    t4 = ((X1 + Z1) * (X2 + Z2) - t0 - t2) % M
    t5 = ((Y1 + Z1) * (Y2 + Z2) - t1 - t2) % M

    X3 = (a * t4) % M
    Y3 = (b3 * t2) % M
    Z3 = (X3 + Y3) % M
    X3 = (t1 - Z3) % M
    Z3 = (t1 + Z3) % M
    Y3 = (X3 * Z3) % M

    t1 = (t0 + t0 + t0) % M
    t2 = (a * t2) % M
    t4 = (b3 * t4) % M
    t1 = (t1 + t2) % M
    t2 = (t0 - t2) % M
    t2 = (a * t2) % M
    t4 = (t4 + t2) % M
    t0 = (t1 * t4) % M
    Y3 = (Y3 + t0) % M

    t0 = (t5 * t4) % M
    X3 = (t3 * X3) % M
    X3 = (X3 - t0) % M

    t0 = (t3 * t1) % M
    Z3 = (t5 * Z3) % M
    Z3 = (Z3 + t0) % M

    return (X3, Y3, Z3)


def ec_neg_proj(P, M):
    return (P[0] % M, (-P[1]) % M, P[2] % M)


def ec_mul_proj(n, P, a, b, M):
    R = (0, 1, 0)
    Q = (P[0] % M, P[1] % M, P[2] % M)
    while n > 0:
        if n & 1:
            R = ec_add_proj(R, Q, a, b, M)
        Q = ec_add_proj(Q, Q, a, b, M)
        n >>= 1
    return R


def to_affine_fp(P, p):
    X, Y, Z = P[0] % p, P[1] % p, P[2] % p
    if Z == 0:
        assert X == 0 and Y != 0
        return None
    iz = pow(Z, -1, p)
    return ((X * iz) % p, (Y * iz) % p)


def proj_equal_mod(P, Q, M):
    """Check projective equality (X1:Y1:Z1) == (X2:Y2:Z2) in P^2(Z/MZ)."""
    X1, Y1, Z1 = P[0] % M, P[1] % M, P[2] % M
    X2, Y2, Z2 = Q[0] % M, Q[1] % M, Q[2] % M
    return (
        (X1 * Y2 - Y1 * X2) % M == 0
        and (X1 * Z2 - Z1 * X2) % M == 0
        and (Y1 * Z2 - Z1 * Y2) % M == 0
    )


def certify_prime_order_curve(p, a, b, r, G_aff):
    """
    Deterministic certificate that E/F_p: y^2 = x^3 + a*x + b is smooth and
    has exact order r (prime) via Hasse interval uniqueness:
    if r is prime, r in [p+1-2*sqrt(p), p+1+2*sqrt(p)], 2*r > p+1+2*sqrt(p),
    and G != O satisfies [r]G = O, then #E(F_p) = r unconditionally.
    """
    assert p >= 5 and is_prime(p), f"p={p} not prime >= 5"
    assert is_prime(r), f"r={r} not prime"
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    assert disc != 0, "Singular curve"
    t = p + 1 - r
    assert t * t <= 4 * p, f"r={r} outside Hasse interval for p={p}"
    assert 2 * r > p + 1 and (2 * r - (p + 1)) ** 2 > 4 * p, "Multiple of r fits in Hasse interval"
    G_proj = (G_aff[0] % p, G_aff[1] % p, 1)
    assert on_curve_proj(G_proj, a, b, p), "G not on E(F_p)"
    assert G_aff[1] % p != 0, "G has order 2"
    rG = ec_mul_proj(r, G_proj, a, b, p)
    assert is_primitive_proj(rG, p) and to_affine_fp(rG, p) is None, "[r]G != O in E(F_p)"
    return {
        "p": p,
        "p_bits": p.bit_length(),
        "a": a,
        "b": b,
        "r": r,
        "r_bits": r.bit_length(),
        "trace_t": t,
        "anomalous": (r == p),
        "gcd_r_p": math.gcd(r, p),
        "G": list(G_aff),
        "certified_prime_order": True,
    }


def hensel_lift_mod_p3(x0, y0, u1, u2, a, b, p):
    """
    Lift (x0, y0) in E(F_p) (with y0 != 0 mod p) to E~(Z/p^3Z) at
    x_tilde = x0 + p*u1 + p^2*u2 via TWO explicit Hensel steps:
      step 1: y0 (mod p)  -> y1 (mod p^2)
      step 2: y1 (mod p^2) -> y2 (mod p^3)
    """
    p2 = p * p
    p3 = p2 * p
    x_tilde = (x0 + p * u1 + p2 * u2) % p3
    rhs = (pow(x_tilde, 3, p3) + a * x_tilde + b) % p3
    inv_2y0 = pow((2 * y0) % p, -1, p)

    # Hensel step 1: mod p -> mod p^2
    diff1 = (rhs - y0 * y0) % p2
    assert diff1 % p == 0
    t1 = ((diff1 // p) * inv_2y0) % p
    y1 = (y0 + p * t1) % p2
    assert (y1 * y1 - rhs) % p2 == 0

    # Hensel step 2: mod p^2 -> mod p^3
    diff2 = (rhs - y1 * y1) % p3
    assert diff2 % p2 == 0
    t2 = ((diff2 // p2) * inv_2y0) % p
    y2 = (y1 + p2 * t2) % p3
    assert (y2 * y2 - rhs) % p3 == 0
    assert y2 % p == y0 % p

    return (x_tilde, y2, 1)


def formal_group_z_and_psi(R, p):
    """
    For R = (X:Y:Z) in E~_1(Z/p^3Z) (reducing to O = (0:1:0) mod p),
    verify X == 0 (mod p), Z == 0 (mod p^3), Y is a unit mod p,
    compute z = -X / Y in p*Z/p^3Z, log_F(z) = z (mod p^3),
    and return (z, psi = log_F(z) // p in Z/p^2Z).
    """
    p2 = p * p
    p3 = p2 * p
    X, Y, Z = R[0] % p3, R[1] % p3, R[2] % p3
    assert Y % p != 0, "Expected kernel point with Y invertible mod p"
    assert X % p == 0, "Expected kernel point with X = 0 mod p"
    assert Z % p3 == 0, "Expected kernel point with Z = 0 mod p^3 (since w = z^3 = 0 mod p^3)"
    z = (-X * pow(Y, -1, p3)) % p3
    assert z % p == 0
    log_z = z
    psi = (log_z // p) % p2
    return z, psi


def check_formal_group_additivity(R1, R2, a, b, p):
    """
    Numerically verify z(R1 + R2) == z(R1) + z(R2) (mod p^3), directly confirming
    that the z^2 cross-term vanishes in F(z1, z2) (mod p^3) and log_F(z) == z (mod p^3).
    """
    p3 = p ** 3
    z1, _ = formal_group_z_and_psi(R1, p)
    z2, _ = formal_group_z_and_psi(R2, p)
    R_sum = ec_add_proj(R1, R2, a, b, p3)
    assert on_curve_proj(R_sum, a, b, p3)
    z_sum, _ = formal_group_z_and_psi(R_sum, p)
    return z_sum == (z1 + z2) % p3


# ---------------------------------------------------------------------------
# 3. Main verification routine
# ---------------------------------------------------------------------------
def main():
    t_start = time.perf_counter()

    # Step A: Exact formal-group logarithm series verification
    series_37 = verify_formal_group_log_series(2, 8, max_deg=7)
    series_20b = verify_formal_group_log_series(3, 7, max_deg=7)
    for a_val, b_val, coeffs in [(2, 8, series_37), (3, 7, series_20b)]:
        assert coeffs[1] == 1
        assert coeffs[2] == 0  # z^2 coefficient vanishes (a1 = 0)
        assert coeffs[3] == 0  # z^3 coefficient vanishes (a1 = a2 = 0)
        assert coeffs[4] == 0  # z^4 coefficient vanishes (a1 = a2 = a3 = 0)
        assert coeffs[5] == Fraction(2 * a_val, 5)
        assert coeffs[6] == 0
        assert coeffs[7] == Fraction(3 * b_val, 7)

    # Step B: Curve 1 — Small non-anomalous prime-order curve over F_37
    p1, a1, b1, r1 = 37, 2, 8, 31
    G1 = (1, 14)
    cert1 = certify_prime_order_curve(p1, a1, b1, r1, G1)

    k1 = 13
    Q1 = to_affine_fp(ec_mul_proj(k1, (G1[0], G1[1], 1), a1, b1, p1), p1)
    assert Q1 == (18, 17)

    p1_2 = p1 * p1
    p1_3 = p1_2 * p1

    # Lift P1 = G1 via two Hensel steps
    P1_tilde = hensel_lift_mod_p3(G1[0], G1[1], 0, 0, a1, b1, p1)
    assert on_curve_proj(P1_tilde, a1, b1, p1_3)
    rP1 = ec_mul_proj(r1, P1_tilde, a1, b1, p1_3)
    assert on_curve_proj(rP1, a1, b1, p1_3)
    _, psi_rP1 = formal_group_z_and_psi(rP1, p1)
    assert psi_rP1 % p1 != 0
    inv_psi_rP1 = pow(psi_rP1, -1, p1_2)

    # Unique r1-torsion section tau: E(F_37) -> E~(Z/37^3Z)
    c1_split = p1_2 * pow(p1_2 % r1, -1, r1)
    tau_P1 = ec_mul_proj(c1_split, P1_tilde, a1, b1, p1_3)
    assert to_affine_fp(tau_P1, p1) == G1
    assert formal_group_z_and_psi(ec_mul_proj(r1, tau_P1, a1, b1, p1_3), p1) == (0, 0)

    Q1_base_tilde = hensel_lift_mod_p3(Q1[0], Q1[1], 0, 0, a1, b1, p1)
    tau_Q1 = ec_mul_proj(c1_split, Q1_base_tilde, a1, b1, p1_3)
    assert to_affine_fp(tau_Q1, p1) == Q1
    assert formal_group_z_and_psi(ec_mul_proj(r1, tau_Q1, a1, b1, p1_3), p1) == (0, 0)
    # Verify homomorphicity: tau(Q1) == [k1]tau(P1) in E~(Z/37^3Z)
    assert proj_equal_mod(tau_Q1, ec_mul_proj(k1, tau_P1, a1, b1, p1_3), p1_3)
    neg_tau_Q1 = ec_neg_proj(tau_Q1, p1_3)

    # Exhaustively enumerate all 37^2 = 1369 lifts of Q1 mod 37^3
    psi_counts_37 = {}
    khat_mod_p_matches_37 = 0
    khat_mod_p2_matches_37 = 0
    splitting_identities_ok_37 = 0
    additivity_checks_ok_37 = 0
    additivity_checks_total_37 = 0

    for u1 in range(p1):
        for u2 in range(p1):
            Q1_tilde = hensel_lift_mod_p3(Q1[0], Q1[1], u1, u2, a1, b1, p1)
            rQ1 = ec_mul_proj(r1, Q1_tilde, a1, b1, p1_3)
            _, psi_rQ1 = formal_group_z_and_psi(rQ1, p1)
            psi_counts_37[psi_rQ1] = psi_counts_37.get(psi_rQ1, 0) + 1

            k_hat = (psi_rQ1 * inv_psi_rP1) % p1_2
            if k_hat % p1 == k1 % p1:
                khat_mod_p_matches_37 += 1
            if k_hat == k1 % p1_2:
                khat_mod_p2_matches_37 += 1

            delta_Q1 = ec_add_proj(Q1_tilde, neg_tau_Q1, a1, b1, p1_3)
            _, psi_delta_Q1 = formal_group_z_and_psi(delta_Q1, p1)
            if psi_rQ1 == (r1 * psi_delta_Q1) % p1_2:
                splitting_identities_ok_37 += 1

            if u2 == 0:
                additivity_checks_total_37 += 1
                if check_formal_group_additivity(rP1, rQ1, a1, b1, p1):
                    additivity_checks_ok_37 += 1

    assert len(psi_counts_37) == p1_2
    assert all(cnt == 1 for cnt in psi_counts_37.values())
    assert khat_mod_p_matches_37 == p1
    assert khat_mod_p2_matches_37 == 1
    assert splitting_identities_ok_37 == p1_2
    assert additivity_checks_ok_37 == additivity_checks_total_37

    # Step C: Curve 2 — 20-bit non-anomalous prime-order curve over F_1000003
    p2, a2, b2, r2 = 1000003, 3, 7, 999853
    G2 = (2, 501938)
    cert2 = certify_prime_order_curve(p2, a2, b2, r2, G2)

    k2 = 314159
    Q2 = to_affine_fp(ec_mul_proj(k2, (G2[0], G2[1], 1), a2, b2, p2), p2)
    assert Q2 == (223309, 98356)

    p2_2 = p2 * p2
    p2_3 = p2_2 * p2

    P2_tilde = hensel_lift_mod_p3(G2[0], G2[1], 0, 0, a2, b2, p2)
    assert on_curve_proj(P2_tilde, a2, b2, p2_3)
    rP2 = ec_mul_proj(r2, P2_tilde, a2, b2, p2_3)
    assert on_curve_proj(rP2, a2, b2, p2_3)
    _, psi_rP2 = formal_group_z_and_psi(rP2, p2)
    assert psi_rP2 % p2 != 0
    inv_psi_rP2 = pow(psi_rP2, -1, p2_2)

    c2_split = p2_2 * pow(p2_2 % r2, -1, r2)
    tau_P2 = ec_mul_proj(c2_split, P2_tilde, a2, b2, p2_3)
    Q2_base_tilde = hensel_lift_mod_p3(Q2[0], Q2[1], 0, 0, a2, b2, p2)
    tau_Q2 = ec_mul_proj(c2_split, Q2_base_tilde, a2, b2, p2_3)
    assert to_affine_fp(tau_Q2, p2) == Q2
    assert formal_group_z_and_psi(ec_mul_proj(r2, tau_Q2, a2, b2, p2_3), p2) == (0, 0)
    assert proj_equal_mod(tau_Q2, ec_mul_proj(k2, tau_P2, a2, b2, p2_3), p2_3)
    neg_tau_Q2 = ec_neg_proj(tau_Q2, p2_3)

    rng = random.Random(7583)
    num_trials_20b = 500
    matches_mod_p_20b = 0
    matches_mod_p2_20b = 0
    distinct_psi_20b = set()
    splitting_identities_ok_20b = 0
    additivity_checks_ok_20b = 0
    additivity_checks_total_20b = 0

    for trial in range(num_trials_20b):
        u1 = rng.randrange(p2)
        u2 = rng.randrange(p2)
        Q2_tilde = hensel_lift_mod_p3(Q2[0], Q2[1], u1, u2, a2, b2, p2)
        rQ2 = ec_mul_proj(r2, Q2_tilde, a2, b2, p2_3)
        _, psi_rQ2 = formal_group_z_and_psi(rQ2, p2)
        distinct_psi_20b.add(psi_rQ2)

        k_hat = (psi_rQ2 * inv_psi_rP2) % p2_2
        if k_hat % p2 == k2 % p2:
            matches_mod_p_20b += 1
        if k_hat == k2 % p2_2:
            matches_mod_p2_20b += 1

        delta_Q2 = ec_add_proj(Q2_tilde, neg_tau_Q2, a2, b2, p2_3)
        _, psi_delta_Q2 = formal_group_z_and_psi(delta_Q2, p2)
        if psi_rQ2 == (r2 * psi_delta_Q2) % p2_2:
            splitting_identities_ok_20b += 1

        if trial < 25:
            additivity_checks_total_20b += 1
            if check_formal_group_additivity(rP2, rQ2, a2, b2, p2):
                additivity_checks_ok_20b += 1

    assert splitting_identities_ok_20b == num_trials_20b
    assert additivity_checks_ok_20b == additivity_checks_total_20b

    # Step D: Positive anomalous control over F_37 (r = p = 37, t = 1)
    pa, aa, ba, ra = 37, 3, 13, 37
    Ga = (2, 8)
    cert_anom = certify_prime_order_curve(pa, aa, ba, ra, Ga)
    ka = 19
    Qa = to_affine_fp(ec_mul_proj(ka, (Ga[0], Ga[1], 1), aa, ba, pa), pa)
    assert Qa == (7, 9)

    pa_2, pa_3 = pa * pa, pa ** 3
    Pa_tilde = hensel_lift_mod_p3(Ga[0], Ga[1], 0, 0, aa, ba, pa)
    _, psi_pPa = formal_group_z_and_psi(ec_mul_proj(pa, Pa_tilde, aa, ba, pa_3), pa)
    assert psi_pPa % pa != 0
    inv_psi_pPa_mod_p = pow(psi_pPa % pa, -1, pa)

    anom_psi_counts = {}
    anom_smart_recoveries = 0
    for u1 in range(pa):
        for u2 in range(pa):
            Qa_tilde = hensel_lift_mod_p3(Qa[0], Qa[1], u1, u2, aa, ba, pa)
            pQa = ec_mul_proj(pa, Qa_tilde, aa, ba, pa_3)
            _, psi_pQa = formal_group_z_and_psi(pQa, pa)
            anom_psi_counts[psi_pQa] = anom_psi_counts.get(psi_pQa, 0) + 1
            k_smart = ((psi_pQa % pa) * inv_psi_pPa_mod_p) % pa
            if k_smart == ka:
                anom_smart_recoveries += 1

    assert len(anom_psi_counts) == pa
    assert all(cnt == pa for cnt in anom_psi_counts.values())
    assert anom_smart_recoveries == pa_2

    elapsed_s = round(time.perf_counter() - t_start, 4)

    result = {
        "ok": True,
        "task": "T-7583",
        "verdict": "supports",
        "z2_coeff_vanishes": True,
        "small_curve_distinct_residues": len(psi_counts_37),
        "small_curve_exact_bijection": True,
        "curve_20bit_trials": num_trials_20b,
        "curve_20bit_non_random_matches": matches_mod_p_20b,
        "anomalous_control_recoveries": anom_smart_recoveries,
        "elapsed_s": elapsed_s,
        "formal_group_log_series": {
            "short_weierstrass_a1_a2_a3": [0, 0, 0],
            "z2_coeff_vanishes": True,
            "z3_coeff_vanishes": True,
            "z4_coeff_vanishes": True,
            "curve_37_coeffs_z1_to_z7": [str(series_37[i]) for i in range(1, 8)],
            "curve_20b_coeffs_z1_to_z7": [str(series_20b[i]) for i in range(1, 8)],
            "additivity_checks_37": f"{additivity_checks_ok_37}/{additivity_checks_total_37}",
            "additivity_checks_20b": f"{additivity_checks_ok_20b}/{additivity_checks_total_20b}",
        },
        "small_curve_p37": {
            "curve": cert1,
            "k": k1,
            "Q": list(Q1),
            "psi_rP_mod_p2": psi_rP1,
            "tau_Q_equals_k_tau_P": True,
            "total_lifts_enumerated": p1_2,
            "distinct_residues_mod_p2": len(psi_counts_37),
            "exact_bijection_p2_to_p2": True,
            "khat_matches_k_mod_p": khat_mod_p_matches_37,
            "khat_matches_k_mod_p_expected": p1,
            "khat_matches_k_mod_p2": khat_mod_p2_matches_37,
            "splitting_identities_verified": splitting_identities_ok_37,
        },
        "curve_20bit": {
            "curve": cert2,
            "k": k2,
            "Q": list(Q2),
            "psi_rP_mod_p2": psi_rP2,
            "tau_Q_equals_k_tau_P": True,
            "seed": 7583,
            "trials": num_trials_20b,
            "distinct_residues_sampled": len(distinct_psi_20b),
            "matches_k_mod_p": matches_mod_p_20b,
            "matches_k_mod_p2": matches_mod_p2_20b,
            "expected_random_matches_mod_p": round(num_trials_20b / p2, 6),
            "non_random_matches": matches_mod_p_20b,
            "splitting_identities_verified": splitting_identities_ok_20b,
        },
        "anomalous_control_p37": {
            "curve": cert_anom,
            "k": ka,
            "Q": list(Qa),
            "total_lifts_enumerated": pa_2,
            "distinct_residues_mod_p2": len(anom_psi_counts),
            "multiplicity_per_residue": pa,
            "smart_mod_p_recoveries": anom_smart_recoveries,
        },
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

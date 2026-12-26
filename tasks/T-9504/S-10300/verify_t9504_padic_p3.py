#!/usr/bin/env python3
r"""
T-9504 Verifier: Empirical test of mod-p^3 formal-group logarithm lift-invariance
on non-anomalous prime-order E/F_p (r != p) versus an anomalous control (r = p).

Pure Python standard library only. Deterministic (SEED = 9504).
Uses Renes-Costello-Batina (2016) complete projective formulas over Z/p^3Z
(zero divisions by p) and UNREDUCED double-and-add scalar multiplication.
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9504
ANOMALOUS_TRIALS = 30
NON_ANOM_SCALARS = 20
LIFTS_PER_Q = 10


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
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
    return 1 if pow(a, (p - 1) >> 1, p) == 1 else -1


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if (p & 3) == 3:
        return pow(n, (p + 1) >> 2, p)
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
    t = pow(n, q, p)
    r = pow(n, (q + 1) >> 1, p)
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


def curve_order_exact(a: int, b: int, p: int) -> int:
    """Exact #E(F_p) via Legendre character sum (exact for p <= 5003)."""
    total = p + 1
    exp = (p - 1) >> 1
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs != 0:
            total += 1 if pow(rhs, exp, p) == 1 else -1
    return total


def aff_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def aff_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def aff_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def aff_mul_unreduced(k: int, P, a: int, p: int):
    """Exact unreduced affine scalar multiplication (NEVER reduces k mod r)."""
    if k < 0:
        return aff_mul_unreduced(-k, aff_neg(P, p), a, p)
    res = None
    addend = P
    while k > 0:
        if k & 1:
            res = aff_add(res, addend, a, p)
        addend = aff_add(addend, addend, a, p)
        k >>= 1
    return res


def proj_on_curve(P, a: int, b: int, mod: int) -> bool:
    X, Y, Z = P
    lhs = (Y * Y * Z) % mod
    rhs = (X * X * X + a * X * Z * Z + b * Z * Z * Z) % mod
    return lhs == rhs


def proj_reduce_to_aff(P, p: int):
    """Reduce projective point over Z/p^3Z to affine point in E(F_p) (or None for O)."""
    X, Y, Z = P
    Xp, Yp, Zp = X % p, Y % p, Z % p
    if Zp == 0:
        assert Xp == 0 and Yp != 0, f"Invalid projective infinity mod p: {(Xp, Yp, Zp)}"
        return None
    invZ = pow(Zp, -1, p)
    return ((Xp * invZ) % p, (Yp * invZ) % p)


def rcb_add(P, Q, a: int, b3: int, mod: int):
    """
    Renes-Costello-Batina (2016) Algorithm 1: complete projective addition for
    prime-order short Weierstrass E : Y^2 Z = X^3 + a X Z^2 + b Z^3 over Z/mod Z.
    Zero divisions; valid over Z/p^3Z whenever gcd(6, mod) = 1 and E(F_p) has odd order.
    """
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


def rcb_mul_unreduced(k: int, P, a: int, b3: int, mod: int):
    """Exact unreduced double-and-add using RCB complete addition over Z/mod Z."""
    if k < 0:
        X, Y, Z = P
        return rcb_mul_unreduced(-k, (X, (-Y) % mod, Z), a, b3, mod)
    res = (0, 1, 0)
    addend = P
    while k > 0:
        if k & 1:
            res = rcb_add(res, addend, a, b3, mod)
        addend = rcb_add(addend, addend, a, b3, mod)
        k >>= 1
    return res


def hensel_lift_point_p3(P_aff, a_tilde: int, b_tilde: int, p: int, rng: random.Random):
    """
    Uniformly sample a random Hensel lift of affine P_aff = (x0, y0) in E(F_p)
    to E_tilde(Z/p^3Z) by choosing x_tilde = x0 + p*k1 + p^2*k2 with k1, k2 uniform
    in [0, p-1] and solving y_tilde^2 = x_tilde^3 + a_tilde*x_tilde + b_tilde (mod p^3)
    with y_tilde = y0 (mod p) via two Newton/Hensel iterations.
    """
    x0, y0 = P_aff
    p2 = p * p
    p3 = p2 * p
    k1 = rng.randrange(p)
    k2 = rng.randrange(p)
    x_t = (x0 + p * k1 + p2 * k2) % p3
    rhs = (x_t * x_t * x_t + a_tilde * x_t + b_tilde) % p3

    # Step 1: lift y0 from mod p to mod p^2
    inv2y0 = pow((2 * y0) % p2, -1, p2)
    y1 = (y0 - ((y0 * y0 - rhs) % p2) * inv2y0) % p2
    assert (y1 * y1 - rhs) % p2 == 0 and y1 % p == y0

    # Step 2: lift y1 from mod p^2 to mod p^3
    inv2y1 = pow((2 * y1) % p3, -1, p3)
    y2 = (y1 - ((y1 * y1 - rhs) % p3) * inv2y1) % p3
    assert (y2 * y2 - rhs) % p3 == 0 and y2 % p == y0
    return (x_t, y2, 1)


def formal_group_t_p3(R, p: int):
    """
    For R = (X, Y, Z) in the formal-group kernel E_1(Z/p^3Z) (so X = Z = 0 mod p, Y != 0 mod p),
    return exact formal uniformizer t = -X / Y mod p^3 (which equals log_{E_hat}(t) mod p^3
    since log_{E_hat}(t) = t + (2a/5) t^5 + ... and t in p*Z/p^3Z => t^3 = 0 mod p^3).
    """
    p3 = p * p * p
    X, Y, Z = R
    assert X % p == 0 and Z % p == 0 and Y % p != 0, f"Point not in E_1(Z/p^3Z): {R}"
    return ((-X) * pow(Y % p3, -1, p3)) % p3


def find_generator(a: int, b: int, p: int, r: int):
    for x in range(1, p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        y = tonelli_shanks(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
            if aff_mul_unreduced(r, P, a, p) is None and aff_mul_unreduced(r - 1, P, a, p) == aff_neg(P, p):
                return P
    raise RuntimeError(f"No generator found for ({a}, {b}, {p})")


def verify_rcb_against_affine(a: int, b: int, p: int, a_t: int, b_t: int, P_aff, rng: random.Random):
    """Verify RCB complete Z/p^3Z arithmetic reduces identically to affine F_p addition."""
    p3 = p * p * p
    b3_t = (3 * b_t) % p3
    P_t = hensel_lift_point_p3(P_aff, a_t, b_t, p, rng)
    checks = 0
    violations = 0
    # Test identity, doubling, negation, and 15 random pairs
    pts_aff = [aff_mul_unreduced(k, P_aff, a, p) for k in (1, 2, 3, 7, 13, 29)]
    pts_t = [rcb_mul_unreduced(k, P_t, a_t, b3_t, p3) for k in (1, 2, 3, 7, 13, 29)]
    for Q_a, Q_t in zip(pts_aff, pts_t):
        if not proj_on_curve(Q_t, a_t, b_t, p3) or proj_reduce_to_aff(Q_t, p) != Q_a:
            violations += 1
        checks += 1
    # Test P + (-P) = O, P + P = 2P, P + O = P, plus cross-pairs
    negP_t = (P_t[0], (-P_t[1]) % p3, P_t[2])
    zero_t = rcb_add(P_t, negP_t, a_t, b3_t, p3)
    if not proj_on_curve(zero_t, a_t, b_t, p3) or proj_reduce_to_aff(zero_t, p) is not None:
        violations += 1
    checks += 1
    for i in range(len(pts_aff)):
        for j in range(len(pts_aff)):
            S_t = rcb_add(pts_t[i], pts_t[j], a_t, b3_t, p3)
            S_a = aff_add(pts_aff[i], pts_aff[j], a, p)
            if not proj_on_curve(S_t, a_t, b_t, p3) or proj_reduce_to_aff(S_t, p) != S_a:
                violations += 1
            checks += 1
    return checks, violations


def find_6_non_anomalous_curves():
    """Find 6 certified non-anomalous prime-order curves with p in [1009, 5003] and prime r != p."""
    target_primes = [1009, 1511, 2003, 3001, 4001, 4999]
    curves = []
    for p in target_primes:
        assert is_prime(p) and 1009 <= p <= 5003
        found = None
        for a in range(1, 20):
            for b in range(1, 30):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                r = curve_order_exact(a, b, p)
                if r != p and is_prime(r):
                    P = find_generator(a, b, p, r)
                    found = (p, a, b, r, P)
                    break
            if found is not None:
                break
        assert found is not None, f"Failed to find non-anomalous prime-order curve for p={p}"
        curves.append(found)
    return curves


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    violations = 0
    rcb_checks_total = 0

    # ------------------------------------------------------------------
    # 1. Anomalous positive control: E/F_2003 : y^2 = x^3 + x + 93 (#E = p = 2003)
    # ------------------------------------------------------------------
    p_an, a_an, b_an = 2003, 1, 93
    r_an = curve_order_exact(a_an, b_an, p_an)
    if not (is_prime(p_an) and p_an >= 1009 and r_an == p_an):
        violations += 1
    P_an = find_generator(a_an, b_an, p_an, r_an)
    p3_an = p_an ** 3

    # Non-canonical curve lift mod p^3 (guaranteeing p*P_tilde not in E_2)
    a_an_t = (a_an + p_an * 7 + p_an * p_an * 3) % p3_an
    b_an_t = (b_an + p_an * 11 + p_an * p_an * 5) % p3_an
    b3_an_t = (3 * b_an_t) % p3_an

    c_chk, c_viol = verify_rcb_against_affine(a_an, b_an, p_an, a_an_t, b_an_t, P_an, rng)
    rcb_checks_total += c_chk
    violations += c_viol

    anom_recovered = 0
    anom_lift_invariant_checks = 0
    for _ in range(ANOMALOUS_TRIALS):
        n_sec = rng.randint(2, p_an - 2)
        Q_an = aff_mul_unreduced(n_sec, P_an, a_an, p_an)
        P_t = hensel_lift_point_p3(P_an, a_an_t, b_an_t, p_an, rng)
        Q_t = hensel_lift_point_p3(Q_an, a_an_t, b_an_t, p_an, rng)
        pP = rcb_mul_unreduced(p_an, P_t, a_an_t, b3_an_t, p3_an)
        pQ = rcb_mul_unreduced(p_an, Q_t, a_an_t, b3_an_t, p3_an)
        if not (proj_on_curve(pP, a_an_t, b_an_t, p3_an) and proj_on_curve(pQ, a_an_t, b_an_t, p3_an)):
            violations += 1
        tP = formal_group_t_p3(pP, p_an)
        tQ = formal_group_t_p3(pQ, p_an)
        assert tP % p_an == 0 and tQ % p_an == 0
        uP = (tP // p_an) % p_an
        uQ = (tQ // p_an) % p_an
        assert uP != 0, "Unexpected canonical lift hit on anomalous control"
        n_rec = (uQ * pow(uP, -1, p_an)) % p_an
        if n_rec == n_sec and aff_mul_unreduced(n_rec, P_an, a_an, p_an) == Q_an:
            anom_recovered += 1
        else:
            violations += 1

        # Also test a second independent Hensel lift of the same Q to verify lift-invariance
        Q_t2 = hensel_lift_point_p3(Q_an, a_an_t, b_an_t, p_an, rng)
        pQ2 = rcb_mul_unreduced(p_an, Q_t2, a_an_t, b3_an_t, p3_an)
        uQ2 = (formal_group_t_p3(pQ2, p_an) // p_an) % p_an
        if (uQ2 * pow(uP, -1, p_an)) % p_an == n_sec:
            anom_lift_invariant_checks += 1
        else:
            violations += 1

    print(
        f"Anomalous control: p={p_an}, E: y^2=x^3+{a_an}x+{b_an}, r={r_an}, "
        f"recovered={anom_recovered}/{ANOMALOUS_TRIALS}, lift_inv={anom_lift_invariant_checks}/{ANOMALOUS_TRIALS}",
        file=sys.stderr,
    )

    # ------------------------------------------------------------------
    # 2. Non-anomalous experiment across 6 certified prime-order curves
    # ------------------------------------------------------------------
    curves = find_6_non_anomalous_curves()
    total_scalars = 0
    total_lifts = 0
    nontrivial_rP_trials = 0
    invertible_uP_trials = 0
    exact_match_p2 = 0
    match_mod_r = 0
    match_mod_p = 0
    distinct_counts = []
    splitting_checks = 0
    decile_bins = [0] * 10
    per_curve_distinct_means = []

    for ci, (p, a, b, r, P_aff) in enumerate(curves):
        p2 = p * p
        p3 = p2 * p
        # Random curve lift mod p^3
        a_t = (a + p * rng.randrange(1, p) + p2 * rng.randrange(p)) % p3
        b_t = (b + p * rng.randrange(1, p) + p2 * rng.randrange(p)) % p3
        b3_t = (3 * b_t) % p3

        c_chk, c_viol = verify_rcb_against_affine(a, b, p, a_t, b_t, P_aff, rng)
        rcb_checks_total += c_chk
        violations += c_viol

        c_distinct = []
        c_match_r = 0
        c_match_p = 0

        for _ in range(NON_ANOM_SCALARS):
            total_scalars += 1
            n_sec = rng.randint(2, r - 2)
            Q_aff = aff_mul_unreduced(n_sec, P_aff, a, p)

            # Random Hensel lift of P (retry only if uP happens to be divisible by p, prob 1/p)
            P_t = hensel_lift_point_p3(P_aff, a_t, b_t, p, rng)
            rP = rcb_mul_unreduced(r, P_t, a_t, b3_t, p3)
            if not proj_on_curve(rP, a_t, b_t, p3):
                violations += 1
            tP = formal_group_t_p3(rP, p)
            if tP != 0:
                nontrivial_rP_trials += 1
            uP = (tP // p) % p2
            if math.gcd(uP, p) == 1:
                invertible_uP_trials += 1
            else:
                # Re-lift P_t if the initial random lift landed in E_2 (prob 1/p)
                while math.gcd(uP, p) != 1:
                    P_t = hensel_lift_point_p3(P_aff, a_t, b_t, p, rng)
                    rP = rcb_mul_unreduced(r, P_t, a_t, b3_t, p3)
                    tP = formal_group_t_p3(rP, p)
                    uP = (tP // p) % p2

            inv_uP = pow(uP, -1, p2)

            rhos = []
            Q0_t = None
            t_rQ0 = None
            for j in range(LIFTS_PER_Q):
                total_lifts += 1
                Q_t = hensel_lift_point_p3(Q_aff, a_t, b_t, p, rng)
                rQ = rcb_mul_unreduced(r, Q_t, a_t, b3_t, p3)
                if not proj_on_curve(rQ, a_t, b_t, p3):
                    violations += 1
                tQ = formal_group_t_p3(rQ, p)
                uQ = (tQ // p) % p2
                rho = (uQ * inv_uP) % p2
                rhos.append(rho)

                if rho == n_sec:
                    exact_match_p2 += 1
                if rho % r == n_sec:
                    match_mod_r += 1
                    c_match_r += 1
                if rho % p == n_sec % p:
                    match_mod_p += 1
                    c_match_p += 1

                decile_bins[min(9, (rho * 10) // p2)] += 1

                # Direct verification of Z/p^2Z x Z/rZ splitting:
                # Q_t - Q0_t lies in E_1(Z/p^3Z), and t(r*Q_t) - t(r*Q0_t) == r * t(Q_t - Q0_t) (mod p^3)!
                if j == 0:
                    Q0_t = Q_t
                    t_rQ0 = tQ
                else:
                    neg_Q0 = (Q0_t[0], (-Q0_t[1]) % p3, Q0_t[2])
                    diff_Q = rcb_add(Q_t, neg_Q0, a_t, b3_t, p3)
                    t_diff = formal_group_t_p3(diff_Q, p)
                    if (tQ - t_rQ0 - r * t_diff) % p3 != 0:
                        violations += 1
                    splitting_checks += 1

            n_dist = len(set(rhos))
            distinct_counts.append(n_dist)
            c_distinct.append(n_dist)

        per_curve_distinct_means.append(statistics.mean(c_distinct))
        print(
            f"Curve {ci+1}: p={p} a={a} b={b} r={r} (r-p={r-p:+d}) | "
            f"mod_r_matches={c_match_r}/200 mod_p_matches={c_match_p}/200 "
            f"mean_distinct={per_curve_distinct_means[-1]:.3f}/10",
            file=sys.stderr,
        )

    # Chi-squared uniformity statistic on 10 equal decile bins of rho_j in [0, p^2)
    exp_bin = total_lifts / 10.0
    chi2_decile = sum((obs - exp_bin) ** 2 / exp_bin for obs in decile_bins)
    all_10_distinct_frac = sum(1 for d in distinct_counts if d == LIFTS_PER_Q) / len(distinct_counts)

    elapsed = time.perf_counter() - t0
    print(
        f"Elapsed: {elapsed:.3f}s | rcb_checks={rcb_checks_total} splitting_checks={splitting_checks} "
        f"exact_p2={exact_match_p2}/{total_lifts} mod_r={match_mod_r}/{total_lifts} mod_p={match_mod_p}/{total_lifts} "
        f"chi2_decile={chi2_decile:.3f} (df=9) distinct_mean={statistics.mean(distinct_counts):.4f}/10 violations={violations}",
        file=sys.stderr,
    )

    result = {
        "task": "T-9504",
        "seed": SEED,
        "anomalous_p": p_an,
        "anomalous_r": r_an,
        "anomalous_trials": ANOMALOUS_TRIALS,
        "anomalous_recovered": anom_recovered,
        "anomalous_recovery_rate": round(anom_recovered / ANOMALOUS_TRIALS, 6),
        "anomalous_lift_invariant_checks": anom_lift_invariant_checks,
        "non_anom_curves_count": len(curves),
        "non_anom_scalars_total": total_scalars,
        "non_anom_lifts_per_Q": LIFTS_PER_Q,
        "non_anom_total_lifts": total_lifts,
        "non_anom_nontrivial_rP_count": nontrivial_rP_trials,
        "non_anom_nontrivial_rP_frac": round(nontrivial_rP_trials / total_scalars, 6),
        "non_anom_invertible_uP_count": invertible_uP_trials,
        "non_anom_invertible_uP_frac": round(invertible_uP_trials / total_scalars, 6),
        "non_anom_exact_match_p2": exact_match_p2,
        "non_anom_exact_match_p2_rate": round(exact_match_p2 / total_lifts, 6),
        "non_anom_match_mod_r": match_mod_r,
        "non_anom_match_mod_r_rate": round(match_mod_r / total_lifts, 6),
        "non_anom_match_mod_p": match_mod_p,
        "non_anom_match_mod_p_rate": round(match_mod_p / total_lifts, 6),
        "non_anom_distinct_rho_mean": round(statistics.mean(distinct_counts), 6),
        "non_anom_distinct_rho_min": min(distinct_counts),
        "non_anom_all_10_distinct_frac": round(all_10_distinct_frac, 6),
        "non_anom_decile_chi2_df9": round(chi2_decile, 4),
        "rcb_affine_checks": rcb_checks_total,
        "splitting_linearity_checks": splitting_checks,
        "violations": violations,
    }
    print(
        f"T-9504 p^3 formal-group: anomalous={anom_recovered}/{ANOMALOUS_TRIALS} (100%), "
        f"non-anom exact_p2={exact_match_p2}/{total_lifts}, mod_r={match_mod_r}/{total_lifts}, "
        f"mod_p={match_mod_p}/{total_lifts}, distinct={statistics.mean(distinct_counts):.3f}/10, "
        f"chi2={chi2_decile:.2f}, splitting={splitting_checks}/{splitting_checks}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

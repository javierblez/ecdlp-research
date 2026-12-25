#!/usr/bin/env python3
"""Deterministic verifier for Universal Montgomery 3-Isogeny Family, Fricke Involution,
Automatic Full 2-Torsion Rationality Preservation, Dual 3-Torsion Rationality Splitting
(p == 1 vs 2 mod 3), Same-B Dual Composition (-Phi_ahat) o Phi_a = [3], and Lossless
Prime-Subgroup ECDLP Transfer (T-0001).

Pure Python stdlib. Deterministic, timing-free JSON output on stdout; raw wall-clock on stderr.
"""

import json
import math
import sys
import time


def inv_mod(a, p):
    a %= p
    if a == 0:
        raise ZeroDivisionError("Zero inverse mod p")
    return pow(a, p - 2, p)


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def sqrt_mod(a, p):
    """Tonelli-Shanks deterministic square root mod odd prime p (returns smaller root in [0, p-1])."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return min(r, p - r)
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
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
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
    return min(r, p - r)


def mont_on_curve(A, B, P, p):
    if P is None:
        return True
    x, y = P
    lhs = (B * y * y) % p
    rhs = (x * x * x + A * x * x + x) % p
    return lhs == rhs


def mont_neg(P, p):
    if P is None:
        return None
    x, y = P
    return (x, (-y) % p)


def mont_add(A, B, P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * x1 * x1 + 2 * A * x1 + 1) % p
        den = (2 * B * y1) % p
        lam = (num * inv_mod(den, p)) % p
    else:
        lam = ((y2 - y1) * inv_mod(x2 - x1, p)) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mont_mul(A, B, k, P, p):
    """Unreduced double-and-add scalar multiplication (NO k %= r reduction)."""
    if k < 0:
        P = mont_neg(P, p)
        k = -k
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = mont_add(A, B, res, cur, p)
        cur = mont_add(A, B, cur, cur, p)
        k >>= 1
    return res


def mont_A(alpha, p):
    num = (-(3 * pow(alpha, 4, p) + 6 * pow(alpha, 2, p) - 1)) % p
    den = (4 * pow(alpha, 3, p)) % p
    return (num * inv_mod(den, p)) % p


def mont_A_codomain(alpha, p):
    num = (-27 * pow(alpha, 4, p) + 18 * pow(alpha, 2, p) + 1) % p
    den = (4 * alpha) % p
    return (num * inv_mod(den, p)) % p


def fricke_alpha(alpha, p):
    return (-inv_mod(3 * alpha, p)) % p


def phi3_eval(alpha, P, p):
    """Same-B normalized Costello-Hisil / Renes Montgomery 3-isogeny:
    x' = x*(a*x - 1)^2 / (x - a)^2
    y' = a*y*(a*x - 1)*(a*x^2 - (3*a^2 - 1)*x + a) / (x - a)^3
    Maps (alpha, +-y_3) and O to O.
    """
    if P is None:
        return None
    x, y = P
    d = (x - alpha) % p
    if d == 0:
        return None
    inv_d = inv_mod(d, p)
    inv_d2 = (inv_d * inv_d) % p
    inv_d3 = (inv_d2 * inv_d) % p
    ax1 = (alpha * x - 1) % p
    xp = (x * ax1 * ax1 * inv_d2) % p
    qpoly = (alpha * x * x - (3 * alpha * alpha - 1) * x + alpha) % p
    yp = (alpha * y * ax1 * qpoly * inv_d3) % p
    return (xp, yp)


def enumerate_mont_points(A, B, p):
    pts = [None]
    invB = inv_mod(B, p)
    for x in range(p):
        rhs = (x * x * x + A * x * x + x) % p
        y2 = (rhs * invB) % p
        if y2 == 0:
            pts.append((x, 0))
        elif legendre(y2, p) == 1:
            y = sqrt_mod(y2, p)
            pts.append((x, y))
            pts.append((x, (p - y) % p))
    return pts


def largest_prime_factor(n):
    d = 2
    best = 1
    rem = n
    while d * d <= rem:
        while rem % d == 0:
            best = d
            rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        best = rem
    return best


def bsgs_mont(A, B, G, Q, r, p):
    """Exact BSGS in prime-order subgroup <G> of order r on M_{A,B}(F_p)."""
    m = math.isqrt(r) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = mont_add(A, B, cur, G, p)
    mG_neg = mont_neg(mont_mul(A, B, m, G, p), p)
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            k = i * m + table[gamma]
            if k < r and mont_mul(A, B, k, G, p) == Q:
                return k
        gamma = mont_add(A, B, gamma, mG_neg, p)
    return None


def select_curve(p, want_full_2tor):
    """Deterministically find smallest (alpha, B) over F_p with rational 3-torsion,
    desired 2-torsion rationality IsSquare(A^2 - 4) == want_full_2tor,
    and prime subgroup order r >= 50 with gcd(3, r) = 1.
    """
    for alpha in range(2, p - 1):
        a2 = (alpha * alpha) % p
        if a2 == 1 or (9 * a2) % p == 1:
            continue
        A = mont_A(alpha, p)
        disc = (A * A - 4) % p
        if disc == 0:
            continue
        is_sq = (legendre(disc, p) == 1)
        if is_sq != want_full_2tor:
            continue
        rhs_alpha = (pow(alpha, 3, p) + A * a2 + alpha) % p
        if rhs_alpha == 0:
            continue
        for B in range(1, min(p, 40)):
            y2 = (rhs_alpha * inv_mod(B, p)) % p
            if legendre(y2, p) != 1:
                continue
            pts = enumerate_mont_points(A, B, p)
            order = len(pts)
            r = largest_prime_factor(order)
            if r >= 50 and r != 3 and order % 3 == 0:
                return alpha, A, B, pts, order, r
    raise RuntimeError(f"No suitable curve found for p={p}, want_full_2tor={want_full_2tor}")


def main():
    t0 = time.perf_counter()

    # 6 primes covering all 4 combinations of (full_2tor in {True, False}) x (p mod 3 in {1, 2}):
    # p mod 3 == 1 (1009, 2029, 2503): (-3/p) = +1 -> dual 3-torsion is F_p-rational (|dual_ker| = 3)
    # p mod 3 == 2 (1511, 3011, 4091): (-3/p) = -1 -> dual 3-torsion is F_{p^2}-rational (|dual_ker(F_p)| = 1)
    specs = [
        (1009, True),
        (1511, False),
        (2029, True),
        (2503, False),
        (3011, True),
        (4091, False),
    ]

    total_curves = len(specs)
    full_2tor_curves = 0
    partial_2tor_curves = 0
    p_mod3_eq1_curves = 0
    p_mod3_eq2_curves = 0
    total_points_checked = 0
    total_curve_eq_pass = 0
    total_dual_forward_pass = 0
    total_dual_reverse_pass = 0
    total_neg_pass = 0
    total_hom_pairs = 0
    total_hom_pass = 0
    total_ecdlp_targets = 0
    total_ecdlp_forward_pass = 0
    total_ecdlp_reverse_pass = 0

    algebra_identities_pass = 0
    fricke_identities_pass = 0
    disc_ratio_pass = 0
    dual_y2_ratio_pass = 0
    legendre_preserve_pass = 0
    two_torsion_count_preserve_pass = 0
    order_equality_pass = 0
    kernel_exact_pass = 0
    dual_kernel_splitting_pass = 0
    generator_order_pass = 0
    violations = 0

    curve_summaries = []

    for idx, (p, want_full_2tor) in enumerate(specs):
        alpha, A, B, pts, order, r = select_curve(p, want_full_2tor)
        Ap = mont_A_codomain(alpha, p)
        ahat = fricke_alpha(alpha, p)

        # 1. Algebraic & Fricke involution identities
        ap_alt = (alpha * (A * alpha - 6 * alpha * alpha + 6)) % p
        if Ap == ap_alt:
            algebra_identities_pass += 1
        else:
            violations += 1

        ahat2 = fricke_alpha(ahat, p)
        if ahat2 == alpha and mont_A(ahat, p) == Ap and mont_A_codomain(ahat, p) == A:
            fricke_identities_pass += 1
        else:
            violations += 1

        # 2. Exact discriminant factorizations & square ratio
        a2 = (alpha * alpha) % p
        lhs_d = (16 * pow(alpha, 6, p) * (A * A - 4)) % p
        rhs_d = (pow(a2 - 1, 3, p) * (9 * a2 - 1)) % p
        lhs_dp = (16 * a2 * (Ap * Ap - 4)) % p
        rhs_dp = ((a2 - 1) * pow(9 * a2 - 1, 3, p)) % p
        ratio_lhs = ((Ap * Ap - 4) * inv_mod(A * A - 4, p)) % p
        sq_base = (a2 * (9 * a2 - 1) * inv_mod(a2 - 1, p)) % p
        ratio_rhs = (sq_base * sq_base) % p
        if lhs_d == rhs_d and lhs_dp == rhs_dp and ratio_lhs == ratio_rhs:
            disc_ratio_pass += 1
        else:
            violations += 1

        # 2b. Exact dual 3-torsion y^2 ratio: rhs(ahat) / rhs(alpha) == (-3) * ((9a^2 - 1)/(9a(a^2 - 1)))^2
        rhs_alpha = (pow(alpha, 3, p) + A * a2 + alpha) % p
        rhs_ahat = (pow(ahat, 3, p) + Ap * pow(ahat, 2, p) + ahat) % p
        c_dual = ((9 * a2 - 1) * inv_mod(9 * alpha * (a2 - 1), p)) % p
        if rhs_ahat == ((-3) * c_dual * c_dual * rhs_alpha) % p:
            dual_y2_ratio_pass += 1
        else:
            violations += 1

        leg_A = legendre(A * A - 4, p)
        leg_Ap = legendre(Ap * Ap - 4, p)
        if leg_A == leg_Ap and (leg_A == 1) == want_full_2tor:
            legendre_preserve_pass += 1
        else:
            violations += 1

        if want_full_2tor:
            full_2tor_curves += 1
        else:
            partial_2tor_curves += 1

        if p % 3 == 1:
            p_mod3_eq1_curves += 1
        else:
            p_mod3_eq2_curves += 1

        # 3. Exhaustive point counts & 2-torsion preservation
        pts_p = enumerate_mont_points(Ap, B, p)
        if len(pts) == len(pts_p):
            order_equality_pass += 1
        else:
            violations += 1

        two_tor_M = sum(1 for P in pts if P is None or P[1] == 0)
        two_tor_Mp = sum(1 for Q in pts_p if Q is None or Q[1] == 0)
        expected_2tor = 4 if want_full_2tor else 2
        if two_tor_M == expected_2tor and two_tor_Mp == expected_2tor:
            two_torsion_count_preserve_pass += 1
        else:
            violations += 1

        # 4. Exhaustive kernel, curve equation, negation, and forward dual composition (-Phi_ahat) o Phi_a = [3]
        y3 = sqrt_mod((rhs_alpha * inv_mod(B, p)) % p, p)
        K = (alpha, y3)
        negK = (alpha, (p - y3) % p)
        expected_ker = {None, K, negK}
        actual_ker = set()

        for P in pts:
            total_points_checked += 1
            Q = phi3_eval(alpha, P, p)
            if Q is None:
                actual_ker.add(P)
            if mont_on_curve(Ap, B, Q, p):
                total_curve_eq_pass += 1
            else:
                violations += 1

            # Negation preservation
            if phi3_eval(alpha, mont_neg(P, p), p) == mont_neg(Q, p):
                total_neg_pass += 1
            else:
                violations += 1

            # Same-B dual composition: (-Phi_ahat)(Phi_alpha(P)) == [3]P
            back = mont_neg(phi3_eval(ahat, Q, p), p)
            triP = mont_mul(A, B, 3, P, p)
            if back == triP:
                total_dual_forward_pass += 1
            else:
                violations += 1

        if actual_ker == expected_ker and mont_mul(A, B, 3, K, p) is None and mont_mul(A, B, 2, K, p) == negK:
            kernel_exact_pass += 1
        else:
            violations += 1

        # 5. Reverse dual composition on all codomain points: (-Phi_alpha)(Phi_ahat(Q)) == [3]Q
        dual_ker = set()
        for Q in pts_p:
            P_back = phi3_eval(ahat, Q, p)
            if P_back is None:
                dual_ker.add(Q)
            if not mont_on_curve(A, B, P_back, p):
                violations += 1
            fwd = mont_neg(phi3_eval(alpha, P_back, p), p)
            triQ = mont_mul(Ap, B, 3, Q, p)
            if fwd == triQ:
                total_dual_reverse_pass += 1
            else:
                violations += 1

        expected_dual_ker_size = 3 if legendre(-3, p) == 1 else 1
        if len(dual_ker) == expected_dual_ker_size:
            dual_kernel_splitting_pass += 1
        else:
            violations += 1

        # 6. Group homomorphism check on 500 deterministic pairs
        n_pts = len(pts)
        for j in range(500):
            i1 = (17 * j * j + 31 * j + 7 + idx * 13) % n_pts
            i2 = (29 * j * j + 53 * j + 11 + idx * 19) % n_pts
            P = pts[i1]
            Q = pts[i2]
            lhs = phi3_eval(alpha, mont_add(A, B, P, Q, p), p)
            rhs = mont_add(Ap, B, phi3_eval(alpha, P, p), phi3_eval(alpha, Q, p), p)
            total_hom_pairs += 1
            if lhs == rhs:
                total_hom_pass += 1
            else:
                violations += 1

        # 7. Prime-order subgroup ECDLP transfer via BSGS (50 deterministic targets)
        cofactor = order // r
        G = None
        for P in pts:
            if P is None:
                continue
            cand = mont_mul(A, B, cofactor, P, p)
            if cand is not None:
                G = cand
                break
        if G is None:
            raise RuntimeError(f"Could not find order-{r} generator on p={p}")

        Gp = phi3_eval(alpha, G, p)
        G_r_zero = mont_mul(A, B, r, G, p) is None
        Gp_r_zero = (Gp is not None) and (mont_mul(Ap, B, r, Gp, p) is None)
        G_dual_3 = mont_neg(phi3_eval(ahat, Gp, p), p) == mont_mul(A, B, 3, G, p)
        if G_r_zero and Gp_r_zero and G_dual_3:
            generator_order_pass += 1
        else:
            violations += 1

        inv3_mod_r = pow(3, r - 2, r)
        for t in range(50):
            k = 1 + ((37 * t * t + 101 * t + 19 + idx * 7) % (r - 1))
            Q = mont_mul(A, B, k, G, p)
            Qp = phi3_eval(alpha, Q, p)
            k_rec = bsgs_mont(Ap, B, Gp, Qp, r, p)
            total_ecdlp_targets += 1
            if k_rec == k:
                total_ecdlp_forward_pass += 1
            else:
                violations += 1

            Q_back = mont_neg(phi3_eval(ahat, Qp, p), p)
            k_back = bsgs_mont(A, B, G, Q_back, r, p)
            if k_back is not None and (k_back * inv3_mod_r) % r == k:
                total_ecdlp_reverse_pass += 1
            else:
                violations += 1

        curve_summaries.append((p, alpha, A, Ap, ahat, B, order, r, two_tor_M, len(dual_ker)))

    res = {
        "total_curves": total_curves,
        "full_2tor_curves": full_2tor_curves,
        "partial_2tor_curves": partial_2tor_curves,
        "p_mod3_eq1_curves": p_mod3_eq1_curves,
        "p_mod3_eq2_curves": p_mod3_eq2_curves,
        "algebra_identities_pass": algebra_identities_pass,
        "fricke_identities_pass": fricke_identities_pass,
        "disc_ratio_pass": disc_ratio_pass,
        "dual_y2_ratio_pass": dual_y2_ratio_pass,
        "legendre_preserve_pass": legendre_preserve_pass,
        "two_torsion_count_preserve_pass": two_torsion_count_preserve_pass,
        "order_equality_pass": order_equality_pass,
        "kernel_exact_pass": kernel_exact_pass,
        "dual_kernel_splitting_pass": dual_kernel_splitting_pass,
        "generator_order_pass": generator_order_pass,
        "total_points_checked": total_points_checked,
        "total_curve_eq_pass": total_curve_eq_pass,
        "total_neg_pass": total_neg_pass,
        "total_dual_forward_pass": total_dual_forward_pass,
        "total_dual_reverse_pass": total_dual_reverse_pass,
        "total_hom_pairs": total_hom_pairs,
        "total_hom_pass": total_hom_pass,
        "total_ecdlp_targets": total_ecdlp_targets,
        "total_ecdlp_forward_pass": total_ecdlp_forward_pass,
        "total_ecdlp_reverse_pass": total_ecdlp_reverse_pass,
        "c0_p": curve_summaries[0][0],
        "c0_alpha": curve_summaries[0][1],
        "c0_A": curve_summaries[0][2],
        "c0_Ap": curve_summaries[0][3],
        "c0_ahat": curve_summaries[0][4],
        "c0_B": curve_summaries[0][5],
        "c0_order": curve_summaries[0][6],
        "c0_r": curve_summaries[0][7],
        "c0_2tor": curve_summaries[0][8],
        "c0_dual_ker": curve_summaries[0][9],
        "c5_p": curve_summaries[5][0],
        "c5_alpha": curve_summaries[5][1],
        "c5_order": curve_summaries[5][6],
        "c5_r": curve_summaries[5][7],
        "c5_2tor": curve_summaries[5][8],
        "c5_dual_ker": curve_summaries[5][9],
        "violations": violations,
    }

    assert violations == 0, f"Found {violations} violations"
    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[timing] verify_t0001_mont3iso.py elapsed={elapsed:.3f}s\n")
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()

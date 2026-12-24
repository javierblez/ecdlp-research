#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-7801:
Explicit Velu 3-isogeny homomorphism phi : E -> E/<Q>, exact order-3 kernel {O, Q, -Q},
codomain discriminant relation u^4 * Delta' = 256 * Delta^3, and dual 3-isogeny
composition phi_hat o phi = [3] and phi o phi_hat = [3] across synthetic curves over
finite prime fields F_p and over Q.

Pure arithmetic geometry; no named cryptographic curves and no ECDLP claims.
Emits flat, timing-free ECDLP_RESULT_JSON.
"""
from fractions import Fraction
import json


def ec_add_fp(P, Q, a, p):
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


def ec_mul3_fp(P, a, p):
    return ec_add_fp(ec_add_fp(P, P, a, p), P, a, p)


def velu_params_fp(a, b, x0, p):
    t = (6 * x0 * x0 + 2 * a) % p
    u = (4 * (x0 * x0 * x0 + a * x0 + b)) % p
    w = (u + x0 * t) % p
    ap = (a - 5 * t) % p
    bp = (b - 7 * w) % p
    return t, u, w, ap, bp


def velu_eval_fp(P, x0, t, u, p):
    if P is None:
        return None
    x, y = P
    if x == x0:
        return None
    zi = pow((x - x0) % p, -1, p)
    zi2 = (zi * zi) % p
    zi3 = (zi2 * zi) % p
    xp = (x + t * zi + u * zi2) % p
    yp = (y * (1 - t * zi2 - 2 * u * zi3)) % p
    return (xp, yp)


def dual_eval_fp(P, x0p, tp, up, p):
    Q = velu_eval_fp(P, x0p, tp, up, p)
    if Q is None:
        return None
    inv9 = pow(9, -1, p)
    inv27 = pow(27, -1, p)
    return ((Q[0] * inv9) % p, (Q[1] * inv27) % p)


def ec_add_q(P, Q, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 + y2 == 0:
            return None
        lam = (3 * x1 * x1 + a) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def ec_mul_q(k, P, a):
    if k < 0:
        P = None if P is None else (P[0], -P[1])
        k = -k
    R = None
    cur = P
    while k:
        if k & 1:
            R = ec_add_q(R, cur, a)
        cur = ec_add_q(cur, cur, a)
        k >>= 1
    return R


def velu_eval_q(P, x0, t, u):
    if P is None:
        return None
    x, y = P
    if x == x0:
        return None
    z = x - x0
    return (x + t / z + u / (z * z), y * (1 - t / (z * z) - 2 * u / (z * z * z)))


def dual_eval_q(P, x0p, tp, up):
    Q = velu_eval_q(P, x0p, tp, up)
    if Q is None:
        return None
    return (Q[0] / 9, Q[1] / 27)


def main():
    primes = [5, 7, 11, 13, 17, 19, 23]
    fp_isogenies_checked = 0
    fp_disc_checks = 0
    fp_on_curve_checks = 0
    fp_hom_pair_checks = 0
    fp_kernel_checks = 0
    fp_dual_phi_hat_phi_checks = 0
    fp_dual_phi_phi_hat_checks = 0
    fp_nonsplit_dual_kernel_cases = 0
    fp_split_dual_kernel_cases = 0
    violations = 0

    for p in primes:
        sq_map = {}
        for y in range(p):
            sq_map.setdefault((y * y) % p, []).append(y)

        # Pick deterministic synthetic curves over F_p that have an F_p-rational 3-torsion point Q = (x0, y0)
        # Parameterize via a, b in F_p, taking up to 6 curves per prime (deterministic first 6 in lexicographic order)
        found_for_p = 0
        for a in range(p):
            if found_for_p >= 6:
                break
            for b in range(p):
                if found_for_p >= 6:
                    break
                disc = (4 * a * a * a + 27 * b * b) % p
                if disc == 0:
                    continue
                # Find an F_p-rational affine 3-torsion point Q = (x0, y0)
                q_pt = None
                for x0 in range(p):
                    psi = (3 * pow(x0, 4, p) + 6 * a * x0 * x0 + 12 * b * x0 - a * a) % p
                    if psi != 0:
                        continue
                    rhs = (x0 * x0 * x0 + a * x0 + b) % p
                    ys = sq_map.get(rhs)
                    if ys and ys[0] != 0:
                        q_pt = (x0, ys[0])
                        break
                if q_pt is None:
                    continue

                found_for_p += 1
                fp_isogenies_checked += 1
                x0, y0 = q_pt
                t, u, w, ap, bp = velu_params_fp(a, b, x0, p)
                discp = (4 * ap * ap * ap + 27 * bp * bp) % p

                # 1. Exact discriminant identity u^4 * disc' == 256 * disc^3
                fp_disc_checks += 1
                if (pow(u, 4, p) * discp) % p != (256 * pow(disc, 3, p)) % p or discp == 0:
                    violations += 1

                # Dual parameters at x0' = -3*x0
                x0p = (-3 * x0) % p
                tp, up, wp, app, bpp = velu_params_fp(ap, bp, x0p, p)
                if app != (81 * a) % p or bpp != (729 * b) % p:
                    violations += 1
                if (3 * pow(x0p, 4, p) + 6 * ap * x0p * x0p + 12 * bp * x0p - ap * ap) % p != 0:
                    violations += 1

                # Track whether dual kernel is F_p-rational (p == 1 mod 3) or non-split (p == 2 mod 3)
                rhsp = (x0p * x0p * x0p + ap * x0p + bp) % p
                if sq_map.get(rhsp):
                    fp_split_dual_kernel_cases += 1
                else:
                    fp_nonsplit_dual_kernel_cases += 1

                # Enumerate all points of E(F_p) and E'(F_p)
                pts_E = [None]
                for x in range(p):
                    for y in sq_map.get((x * x * x + a * x + b) % p, []):
                        pts_E.append((x, y))
                pts_Ep = [None]
                for x in range(p):
                    for y in sq_map.get((x * x * x + ap * x + bp) % p, []):
                        pts_Ep.append((x, y))

                # 2. Check phi maps E -> E', exact kernel {O, Q, -Q}, and phi_hat(phi(P)) == 3*P
                ker = []
                phi_map = {}
                for P in pts_E:
                    img = velu_eval_fp(P, x0, t, u, p)
                    phi_map[P] = img
                    fp_on_curve_checks += 1
                    if img is not None:
                        if (img[1] * img[1] - (img[0] ** 3 + ap * img[0] + bp)) % p != 0:
                            violations += 1
                    else:
                        ker.append(P)
                    fp_dual_phi_hat_phi_checks += 1
                    if dual_eval_fp(img, x0p, tp, up, p) != ec_mul3_fp(P, a, p):
                        violations += 1

                fp_kernel_checks += 1
                expected_ker = {None, (x0, y0), (x0, (-y0) % p)}
                if set(ker) != expected_ker or len(ker) != 3:
                    violations += 1

                # 3. Exhaustive homomorphism check phi(P1 + P2) == phi(P1) + phi(P2) for ALL pairs!
                for P1 in pts_E:
                    for P2 in pts_E:
                        fp_hom_pair_checks += 1
                        lhs = phi_map[ec_add_fp(P1, P2, a, p)]
                        rhs = ec_add_fp(phi_map[P1], phi_map[P2], ap, p)
                        if lhs != rhs:
                            violations += 1

                # 4. Exhaustive reverse dual check phi(phi_hat(P')) == 3*P' for ALL P' in E'(F_p)
                for Pp in pts_Ep:
                    fp_dual_phi_phi_hat_checks += 1
                    lhs = velu_eval_fp(dual_eval_fp(Pp, x0p, tp, up, p), x0, t, u, p)
                    rhs = ec_mul3_fp(Pp, ap, p)
                    if lhs != rhs:
                        violations += 1

    # ---------------------------------------------------------------
    # Characteristic-0 (Q) exact rational verification on 3 synthetic curves
    # with explicit rational 3-torsion point Q = (x0, y0) and infinite-order or non-kernel points.
    # Parameterization: x0 = s^2 / 3, t = 4*y0*s, u = 4*y0^2, a = (t - 6*x0^2)/2, b = y0^2 - x0^3 - a*x0.
    # ---------------------------------------------------------------
    q_curves_checked = 0
    q_hom_checks = 0
    q_dual_checks = 0
    # Curve 1: y^2 = x^3 + 1 (a=0, b=1), Q = (0, 1) (order 3), P = (2, 3) (order 6)
    # Curve 2: y^2 = x^3 - 21*x + 37 (s=3, y0=1 => x0=3, a=-21, b=37), Q = (3, 1), P = (4, 4) (16 = 64 - 84 + 37 = 17? no, check x=1: 1-21+37=17; x=-1: -1+21+37=57; x=-3: -27+63+37=73; x=-4: -64+84+37=57; x=0: 37; pick curves with an explicit rational point!)
    # Curve 2: y^2 = x^3 + 16 (a=0, b=16), Q = (0, 4) (order 3); also check y^2 = x^3 - 432*x + ...
    # Curve 3: s=3, y0=2 => x0=3, t=24, u=16, a=-15, b=22 -> x=2: 8-30+22=0 => P=(2, 0) (2-torsion!), and x=-3: -27+45+22=40; x=6: 216-90+22=148; x=-1: -1+15+22=36 => P=(-1, 6)!
    # Curve 4: s=3, y0=3 => x0=3, t=36, u=36, a=-9, b=9 -> x=0: y=3 => P=(0, 3)! x=1: 1-9+9=1 => P2=(1, 1)!
    q_cases = [
        (Fraction(0), Fraction(1), Fraction(0), Fraction(1), [Fraction(2), Fraction(-1)]),
        (Fraction(-15), Fraction(22), Fraction(3), Fraction(2), [Fraction(2), Fraction(-1)]),
        (Fraction(-9), Fraction(9), Fraction(3), Fraction(3), [Fraction(0), Fraction(1)]),
    ]
    for a, b, x0, y0, xs in q_cases:
        q_curves_checked += 1
        disc = 4 * a ** 3 + 27 * b ** 2
        assert disc != 0
        assert y0 * y0 == x0 ** 3 + a * x0 + b
        assert 3 * x0 ** 4 + 6 * a * x0 ** 2 + 12 * b * x0 - a ** 2 == 0
        t = 6 * x0 * x0 + 2 * a
        u = 4 * y0 * y0
        w = u + x0 * t
        ap = a - 5 * t
        bp = b - 7 * w
        discp = 4 * ap ** 3 + 27 * bp ** 2
        if u ** 4 * discp != 256 * disc ** 3 or discp == 0:
            violations += 1
        x0p = -3 * x0
        tp = 6 * x0p * x0p + 2 * ap
        up = 4 * (x0p ** 3 + ap * x0p + bp)
        wp = up + x0p * tp
        if ap - 5 * tp != 81 * a or bp - 7 * wp != 729 * b:
            violations += 1

        # Build small finite subset of rational points on E(Q) from Q, -Q, and seed points
        pts = [None, (x0, y0), (x0, -y0)]
        for x in xs:
            rhs = x ** 3 + a * x + b
            # exact integer square root since these are integer squares
            import math
            assert rhs.denominator == 1 and rhs.numerator >= 0
            ys = math.isqrt(rhs.numerator)
            assert ys * ys == rhs.numerator
            P = (x, Fraction(ys))
            pts.append(P)
            pts.append(ec_add_q(P, (x0, y0), a))
            pts.append(ec_add_q(P, P, a))
            pts.append(ec_mul_q(3, P, a))
        # Deduplicate deterministically
        uniq = []
        for P in pts:
            if P not in uniq:
                uniq.append(P)

        for P in uniq:
            img = velu_eval_q(P, x0, t, u)
            if img is not None:
                if img[1] ** 2 != img[0] ** 3 + ap * img[0] + bp:
                    violations += 1
            q_dual_checks += 1
            if dual_eval_q(img, x0p, tp, up) != ec_mul_q(3, P, a):
                violations += 1
        for P1 in uniq:
            for P2 in uniq:
                q_hom_checks += 1
                lhs = velu_eval_q(ec_add_q(P1, P2, a), x0, t, u)
                rhs = ec_add_q(velu_eval_q(P1, x0, t, u), velu_eval_q(P2, x0, t, u), ap)
                if lhs != rhs:
                    violations += 1

    res = {
        "ok": violations == 0,
        "violations": violations,
        "fp_primes_count": len(primes),
        "fp_isogenies_checked": fp_isogenies_checked,
        "fp_disc_checks": fp_disc_checks,
        "fp_on_curve_checks": fp_on_curve_checks,
        "fp_hom_pair_checks": fp_hom_pair_checks,
        "fp_kernel_checks": fp_kernel_checks,
        "fp_dual_phi_hat_phi_checks": fp_dual_phi_hat_phi_checks,
        "fp_dual_phi_phi_hat_checks": fp_dual_phi_phi_hat_checks,
        "fp_split_dual_kernel_cases": fp_split_dual_kernel_cases,
        "fp_nonsplit_dual_kernel_cases": fp_nonsplit_dual_kernel_cases,
        "q_curves_checked": q_curves_checked,
        "q_hom_checks": q_hom_checks,
        "q_dual_checks": q_dual_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7801 Velu 3-isogeny verifier: synthetic curves over F_p (p in [5..23]) and Q.")
    print(f"fp_isogenies={fp_isogenies_checked} hom_pairs={fp_hom_pair_checks} "
          f"dual_checks={fp_dual_phi_hat_phi_checks + fp_dual_phi_phi_hat_checks} "
          f"q_curves={q_curves_checked} violations={violations}")
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

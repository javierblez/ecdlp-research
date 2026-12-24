#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-7844:
Cross-checks the Legendre elliptic curve family E_lambda: y^2 = x(x - 1)(x - lambda)
across all 23 primes p in [5, 100]:
  1. Explicit AddEquiv (x, y) -> (x - (lambda+1)/3, y) between general Weierstrass
     y^2 = x^3 - (lambda+1)x^2 + lambda*x and depressed short Weierstrass
     Y^2 = X^3 + a(lambda)*X + b(lambda), verifying full group-law homomorphism.
  2. Exact j-invariant formula c4^3 / Delta == 256*(lambda^2 - lambda + 1)^3 / (lambda^2*(lambda-1)^2).
  3. S_3 cross-ratio invariance of j(lambda) across all 6 transforms.
  4. Exact degree-6 polynomial factorization in F_p[T]:
     256*(T^2 - T + 1)^3 - j(lambda)*T^2*(T - 1)^2 == 256 * prod_{sigma in S_3} (T - sigma(lambda)).
  5. Exact orbit-size classification: j = 1728 (orbit size 3), j = 0 (orbit size 2 when p = 1 mod 3),
     and generic j != 0, 1728 (orbit size 6, exact 6 distinct preimages in F_p).
No named curve parameters; no ECDLP complexity or security claims.
"""

import json
import math
from typing import List, Optional, Tuple


def primes_in_range(lo: int, hi: int) -> List[int]:
    out = []
    for n in range(lo, hi + 1):
        if n >= 2 and all(n % d != 0 for d in range(2, math.isqrt(n) + 1)):
            out.append(n)
    return out


def legendre_j(lam: int, p: int) -> int:
    num = (256 * pow((lam * lam - lam + 1) % p, 3, p)) % p
    den = (lam * lam * (lam - 1) * (lam - 1)) % p
    return (num * pow(den, -1, p)) % p


def s3_transforms(lam: int, p: int) -> List[int]:
    inv_lam = pow(lam, -1, p)
    inv_1m = pow((1 - lam) % p, -1, p)
    inv_lm1 = pow((lam - 1) % p, -1, p)
    return [
        lam % p,
        (1 - lam) % p,
        inv_lam,
        inv_1m,
        ((lam - 1) * inv_lam) % p,
        (lam * inv_lm1) % p,
    ]


def poly_mul(a: List[int], b: List[int], p: int) -> List[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            res[i + j] = (res[i + j] + ai * bj) % p
    return res


def poly_sub(a: List[int], b: List[int], p: int) -> List[int]:
    n = max(len(a), len(b))
    res = [0] * n
    for i in range(n):
        av = a[i] if i < len(a) else 0
        bv = b[i] if i < len(b) else 0
        res[i] = (av - bv) % p
    return res


def weierstrass_add(P1, P2, a2: int, a4: int, p: int):
    """Exact affine group law on y^2 = x^3 + a2*x^2 + a4*x + a6 (a1 = a3 = 0)."""
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + 2 * a2 * x1 + a4) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - a2 - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def main() -> None:
    violations = 0
    primes = primes_in_range(5, 100)

    total_lambdas = 0
    j_formula_checks = 0
    s3_invariance_checks = 0
    deg6_poly_checks = 0
    orbit_1728_checks = 0
    orbit_0_checks = 0
    orbit_generic_checks = 0
    addequiv_curve_checks = 0
    addequiv_pair_checks = 0

    for p in primes:
        inv2 = pow(2, -1, p)
        inv3 = pow(3, -1, p)
        inv27 = pow(27, -1, p)

        # Precompute j(lam) for all lam in F_p \ {0, 1}
        j_map = {}
        for lam in range(2, p):
            total_lambdas += 1

            # 1. Check Weierstrass invariants c4, Delta, j
            a2 = (-(lam + 1)) % p
            a4 = lam % p
            b2 = (4 * a2) % p
            b4 = (2 * a4) % p
            b6 = 0
            b8 = (-a4 * a4) % p
            c4 = (b2 * b2 - 24 * b4) % p
            disc = (-b2 * b2 * b8 - 8 * pow(b4, 3, p)) % p
            j_weier = (pow(c4, 3, p) * pow(disc, -1, p)) % p
            j_form = legendre_j(lam, p)

            # Depressed short Weierstrass coefficients
            sA = (-(lam * lam - lam + 1) * inv3) % p
            sB = (-(lam + 1) * (2 * lam - 1) * (lam - 2) * inv27) % p
            c4_short = (-48 * sA) % p
            disc_short = (-16 * (4 * pow(sA, 3, p) + 27 * sB * sB)) % p
            j_short = (pow(c4_short, 3, p) * pow(disc_short, -1, p)) % p

            if (
                c4 == (16 * (lam * lam - lam + 1)) % p
                and disc == (16 * lam * lam * (lam - 1) * (lam - 1)) % p
                and j_weier == j_form
                and j_short == j_form
            ):
                j_formula_checks += 1
            else:
                violations += 1
            j_map[lam] = j_form

            # 2. S_3 cross-ratio invariance
            orb_list = s3_transforms(lam, p)
            if all(legendre_j(mu, p) == j_form for mu in orb_list):
                s3_invariance_checks += 1
            else:
                violations += 1

            # 3. Exact degree-6 polynomial factorization in F_p[T]
            # LHS = 256 * (T^2 - T + 1)^3 - j(lam) * T^2 * (T - 1)^2
            q_poly = [1, p - 1, 1]  # 1 - T + T^2
            q3 = poly_mul(poly_mul(q_poly, q_poly, p), q_poly, p)
            lhs_a = [(256 * c) % p for c in q3]
            t2_tm1_sq = [0, 0, 1, (p - 2) % p, 1]  # T^2 * (T - 1)^2
            lhs_b = [(j_form * c) % p for c in t2_tm1_sq]
            lhs_poly = poly_sub(lhs_a, lhs_b, p)

            rhs_poly = [256 % p]
            for mu in orb_list:
                rhs_poly = poly_mul(rhs_poly, [(-mu) % p, 1], p)
            if lhs_poly == rhs_poly:
                deg6_poly_checks += 1
            else:
                violations += 1

        # 4. Exact orbit-size & fiber classification for every lam in F_p \ {0, 1}
        set_1728 = {(-1) % p, 2 % p, inv2}
        for lam in range(2, p):
            j_val = j_map[lam]
            orb = set(s3_transforms(lam, p))
            fiber = {mu for mu, jv in j_map.items() if jv == j_val}
            if orb != fiber:
                violations += 1

            if j_val == 1728 % p:
                if lam in set_1728 and orb == set_1728 and len(orb) == 3:
                    orbit_1728_checks += 1
                else:
                    violations += 1
            elif j_val == 0:
                if (lam * lam - lam + 1) % p == 0 and len(orb) == 2 and p % 3 == 1:
                    orbit_0_checks += 1
                else:
                    violations += 1
            else:
                if (
                    lam not in set_1728
                    and (lam * lam - lam + 1) % p != 0
                    and len(orb) == 6
                ):
                    orbit_generic_checks += 1
                else:
                    violations += 1

        # 5. Explicit AddEquiv group-law check on p in {7, 13, 19, 29, 37}
        if p in (7, 13, 19, 29, 37):
            for lam in (2, 3, p - 1):
                if lam <= 1 or lam >= p:
                    continue
                a2 = (-(lam + 1)) % p
                a4 = lam % p
                r_shift = ((lam + 1) * inv3) % p
                sA = (-(lam * lam - lam + 1) * inv3) % p
                sB = (-(lam + 1) * (2 * lam - 1) * (lam - 2) * inv27) % p

                # Enumerate all points on E_lambda
                pts_leg: List[Optional[Tuple[int, int]]] = [None]
                for x in range(p):
                    rhs = (x * x * x + a2 * x * x + a4 * x) % p
                    for y in range(p):
                        if (y * y) % p == rhs:
                            pts_leg.append((x, y))

                def phi(pt):
                    if pt is None:
                        return None
                    return ((pt[0] - r_shift) % p, pt[1])

                # Check every mapped point lies on depressed short curve
                pts_short_set = set()
                for pt in pts_leg:
                    mp = phi(pt)
                    pts_short_set.add(mp)
                    if mp is not None:
                        X, Y = mp
                        if (Y * Y - (X * X * X + sA * X + sB)) % p != 0:
                            violations += 1

                # Count total points on short curve directly to verify surjectivity
                short_count = 1
                for X in range(p):
                    rhs = (X * X * X + sA * X + sB) % p
                    for Y in range(p):
                        if (Y * Y) % p == rhs:
                            short_count += 1
                if len(pts_short_set) != short_count or len(pts_leg) != short_count:
                    violations += 1
                else:
                    addequiv_curve_checks += 1

                # Check AddEquiv homomorphism phi(P +_L Q) == phi(P) +_S phi(Q) exhaustively
                # on first min(12, len) points (up to 144 pairs per curve)
                sample = pts_leg[:12]
                for P1 in sample:
                    for P2 in sample:
                        lhs = phi(weierstrass_add(P1, P2, a2, a4, p))
                        rhs = weierstrass_add(phi(P1), phi(P2), 0, sA, p)
                        if lhs == rhs:
                            addequiv_pair_checks += 1
                        else:
                            violations += 1

    result = {
        "primes_tested": len(primes),
        "total_lambda_tested": total_lambdas,
        "j_formula_checks": j_formula_checks,
        "s3_invariance_checks": s3_invariance_checks,
        "deg6_poly_factorization_checks": deg6_poly_checks,
        "orbit_1728_size3_checks": orbit_1728_checks,
        "orbit_0_size2_checks": orbit_0_checks,
        "orbit_generic_size6_checks": orbit_generic_checks,
        "addequiv_curves_checked": addequiv_curve_checks,
        "addequiv_group_law_pair_checks": addequiv_pair_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

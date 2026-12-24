#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7828: reduced 4-torsion division
polynomial f_4(x), exact order-4 characterization, explicit Bezout coprimality
and separability identities, |E[4]| <= 16, and E[2]-coset doubling fibers over
nonsingular short Weierstrass curves over F_p (p in [5..23]).

Emits flat timing-free scalar ECDLP_RESULT_JSON. Pure arithmetic geometry;
no named cryptographic curves and no ECDLP complexity or security claim.
"""
import json


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def eval_g(a: int, b: int, x: int, p: int) -> int:
    return (x * x * x + a * x + b) % p


def eval_f4(a: int, b: int, x: int, p: int) -> int:
    return (
        pow(x, 6, p)
        + 5 * a * pow(x, 4, p)
        + 20 * b * pow(x, 3, p)
        - 5 * a * a * pow(x, 2, p)
        - 4 * a * b * x
        - 8 * b * b
        - pow(a, 3, p)
    ) % p


def eval_df4(a: int, b: int, x: int, p: int) -> int:
    return (
        6 * pow(x, 5, p)
        + 20 * a * pow(x, 3, p)
        + 60 * b * pow(x, 2, p)
        - 10 * a * a * x
        - 4 * a * b
    ) % p


def eval_U1(a: int, b: int, x: int, p: int) -> int:
    return (-16 * pow(a, 3, p) - 27 * b * b + 27 * a * b * x - 18 * a * a * x * x) % p


def eval_V1(a: int, b: int, x: int, p: int) -> int:
    return (
        61 * pow(a, 3, p) * b
        + 513 * pow(b, 3, p)
        - (98 * pow(a, 4, p) + 405 * a * b * b) * x
        + 234 * a * a * b * pow(x, 2, p)
        + (88 * pow(a, 3, p) + 27 * b * b) * pow(x, 3, p)
        - 27 * a * b * pow(x, 4, p)
        + 18 * a * a * pow(x, 5, p)
    ) % p


def eval_U2(a: int, b: int, x: int, p: int) -> int:
    return (
        -512 * pow(a, 3, p)
        - 2916 * b * b
        + 990 * a * b * x
        + 540 * a * a * pow(x, 2, p)
        - 270 * b * pow(x, 3, p)
        + 180 * a * pow(x, 4, p)
    ) % p


def eval_V2(a: int, b: int, x: int, p: int) -> int:
    return (
        25 * a * a * b
        + (202 * pow(a, 3, p) + 936 * b * b) * x
        - 390 * a * b * pow(x, 2, p)
        - 140 * a * a * pow(x, 3, p)
        + 45 * b * pow(x, 4, p)
        - 30 * a * pow(x, 5, p)
    ) % p


def weier_double(P, a: int, p: int):
    if P is None:
        return None
    x, y = P
    if y == 0:
        return None
    L = ((3 * x * x + a) * pow((2 * y) % p, -1, p)) % p
    x2 = (L * L - 2 * x) % p
    y2 = (L * (x - x2) - y) % p
    return (x2, y2)


def main() -> None:
    primes = [p for p in range(5, 24) if is_prime(p)]
    violations = 0

    curves_checked = 0
    point_checks = 0
    exact_ord4_points = 0
    bezout_eval_checks = 0
    max_e4_card_observed = 0
    max_fiber_card_observed = 0

    for p in primes:
        # Deterministic grid of (a, b) per prime
        a_vals = list(range(p)) if p <= 11 else [0, 1, 2, 3, 4, p - 1]
        b_vals = list(range(p)) if p <= 11 else [0, 1, 2, 3, 4, p - 1]

        for a in a_vals:
            for b in b_vals:
                D = (4 * pow(a, 3, p) + 27 * b * b) % p
                if D == 0:
                    continue
                curves_checked += 1
                D2 = (D * D) % p

                # Check both Bezout identities at all x in F_p
                for x in range(p):
                    bezout_eval_checks += 1
                    lhs1 = (eval_U1(a, b, x, p) * eval_f4(a, b, x, p) + eval_V1(a, b, x, p) * eval_g(a, b, x, p)) % p
                    lhs2 = (eval_U2(a, b, x, p) * eval_f4(a, b, x, p) + eval_V2(a, b, x, p) * eval_df4(a, b, x, p)) % p
                    if lhs1 != D2 or lhs2 != (32 * D2) % p:
                        violations += 1

                # Enumerate all points on E(F_p)
                pts = [None]
                for x in range(p):
                    rhs = eval_g(a, b, x, p)
                    for y in range(p):
                        if (y * y) % p == rhs:
                            pts.append((x, y))

                e2 = []
                e4 = []
                fibers = {}
                for P in pts:
                    point_checks += 1
                    P2 = weier_double(P, a, p)
                    P4 = weier_double(P2, a, p)
                    fibers[P2] = fibers.get(P2, 0) + 1
                    if P2 is None:
                        e2.append(P)
                    if P4 is None:
                        e4.append(P)
                    if P is not None:
                        x, y = P
                        is_ord4 = (P2 is not None) and (P4 is None)
                        f4_zero = (y != 0) and (eval_f4(a, b, x, p) == 0)
                        if is_ord4 != f4_zero:
                            violations += 1
                        if is_ord4:
                            exact_ord4_points += 1
                        if P2 is not None:
                            # Exact doubling y-coordinate identity 8*y^3*y2 == f4(x)
                            if (8 * pow(y, 3, p) * P2[1]) % p != eval_f4(a, b, x, p):
                                violations += 1

                if len(e2) > 4 or len(e4) > 16:
                    violations += 1
                if len(e4) > max_e4_card_observed:
                    max_e4_card_observed = len(e4)
                for cnt in fibers.values():
                    if cnt > len(e2) or cnt > 4:
                        violations += 1
                    if cnt > max_fiber_card_observed:
                        max_fiber_card_observed = cnt

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "curves_checked": curves_checked,
        "point_checks": point_checks,
        "exact_ord4_points": exact_ord4_points,
        "bezout_eval_checks": bezout_eval_checks,
        "max_e4_card_observed": max_e4_card_observed,
        "max_fiber_card_observed": max_fiber_card_observed,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7828 4-torsion division polynomial verifier: F_p (p in [5..23]).")
    print(
        f"curves={curves_checked} pts={point_checks} ord4={exact_ord4_points} "
        f"bezout={bezout_eval_checks} max_e4={max_e4_card_observed} violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

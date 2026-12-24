#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7827: Short Weierstrass j-invariant
classification, explicit scaling AddEquiv isomorphisms, exact automorphism group
orders (2, 4, 6), and quadratic/quartic/sextic twist classes over F_p (p in [5..23]).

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


def short_j(a: int, b: int, p: int) -> int:
    D = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    return (1728 * 4 * pow(a, 3, p) * pow(D, -1, p)) % p


def weier_pts(a: int, b: int, p: int):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y))
    return pts


def weier_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        L = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        L = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (L * L - x1 - x2) % p
    y3 = (L * (x1 - x3) - y1) % p
    return (x3, y3)


def scale_pt(P, u: int, p: int):
    if P is None:
        return None
    u2 = (u * u) % p
    u3 = (u2 * u) % p
    return ((u2 * P[0]) % p, (u3 * P[1]) % p)


def main() -> None:
    primes = [p for p in range(5, 24) if is_prime(p)]
    violations = 0

    curves_checked = 0
    aut_checks = 0
    j_pair_checks = 0
    scale_hom_pair_checks = 0
    sextic_twist_checks = 0
    quartic_twist_checks = 0
    quadratic_twist_checks = 0

    for p in primes:
        has_i = any((x * x) % p == p - 1 for x in range(p))
        has_w = any((x * x + x + 1) % p == 0 for x in range(p))
        sqs = {(x * x) % p for x in range(1, p)}
        pows4 = {pow(x, 4, p) for x in range(1, p)}
        pows6 = {pow(x, 6, p) for x in range(1, p)}

        # Enumerate all nonsingular curves over F_p for p <= 13, and a deterministic grid for p > 13
        if p <= 13:
            a_vals = list(range(p))
            b_vals = list(range(p))
        else:
            a_vals = [0, 1, 2, 3, p - 1]
            b_vals = [0, 1, 2, 3, p - 1]

        by_j = {}
        for a in a_vals:
            for b in b_vals:
                D = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
                if D == 0:
                    continue
                curves_checked += 1
                j = short_j(a, b, p)
                # Check j=0 <-> a=0 and j=1728 <-> b=0
                if (j == 0) != (a == 0):
                    violations += 1
                if (j == (1728 % p)) != (b == 0):
                    violations += 1

                # Check scaling automorphism group size
                aut_checks += 1
                auts = [u for u in range(1, p) if (pow(u, 4, p) * a) % p == a and (pow(u, 6, p) * b) % p == b]
                if a != 0 and b != 0:
                    exp_aut = 2
                elif b == 0:
                    exp_aut = 4 if has_i else 2
                else:
                    exp_aut = 6 if has_w else 2
                if len(auts) != exp_aut:
                    violations += 1

                by_j.setdefault(j, []).append((a, b))

        # Check complete j-invariant twist classification across pairs with identical j
        for j, group in by_j.items():
            a1, b1 = group[0]
            for a2, b2 in group:
                j_pair_checks += 1
                exists_u = any(
                    (pow(u, 4, p) * a1) % p == a2 and (pow(u, 6, p) * b1) % p == b2
                    for u in range(1, p)
                )
                if a1 == 0:
                    sextic_twist_checks += 1
                    ratio = (b2 * pow(b1, -1, p)) % p
                    if a2 != 0 or exists_u != (ratio in pows6):
                        violations += 1
                elif b1 == 0:
                    quartic_twist_checks += 1
                    ratio = (a2 * pow(a1, -1, p)) % p
                    if b2 != 0 or exists_u != (ratio in pows4):
                        violations += 1
                else:
                    quadratic_twist_checks += 1
                    c = (a1 * b2 * pow((a2 * b1) % p, -1, p)) % p
                    if (c * c * a1) % p != a2 or (pow(c, 3, p) * b1) % p != b2:
                        violations += 1
                    if exists_u != (c in sqs):
                        violations += 1

        # Exhaustively verify scaleEquiv AddEquiv homomorphism on 3 representative curves (j=0, j=1728, generic)
        reps = [(0, 1), (1, 0)]
        for a in range(1, p):
            if (4 * pow(a, 3, p) + 27) % p != 0:
                reps.append((a, 1))
                break
        u = 2 if p > 5 else 2
        for a, b in reps:
            a2 = (pow(u, 4, p) * a) % p
            b2 = (pow(u, 6, p) * b) % p
            if short_j(a2, b2, p) != short_j(a, b, p):
                violations += 1
            pts1 = weier_pts(a, b, p)
            pts2_set = set(weier_pts(a2, b2, p))
            if len(pts1) != len(pts2_set):
                violations += 1
            for P in pts1:
                sP = scale_pt(P, u, p)
                if sP not in pts2_set:
                    violations += 1
                for Q in pts1:
                    scale_hom_pair_checks += 1
                    if scale_pt(weier_add(P, Q, a, p), u, p) != weier_add(sP, scale_pt(Q, u, p), a2, p):
                        violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "curves_checked": curves_checked,
        "aut_checks": aut_checks,
        "j_pair_checks": j_pair_checks,
        "sextic_twist_checks": sextic_twist_checks,
        "quartic_twist_checks": quartic_twist_checks,
        "quadratic_twist_checks": quadratic_twist_checks,
        "scale_hom_pair_checks": scale_hom_pair_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7827 Short Weierstrass j-invariant & twist verifier: F_p (p in [5..23]).")
    print(
        f"curves={curves_checked} auts={aut_checks} j_pairs={j_pair_checks} "
        f"scale_hom_pairs={scale_hom_pair_checks} violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

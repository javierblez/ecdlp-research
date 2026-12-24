#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7817: complete twisted Edwards
curve group law (completeness, closure, group axioms) and explicit AddEquiv
isomorphism to Mathlib-convention WeierstrassCurve.Affine.Point across
synthetic complete twisted Edwards curves over F_p (p in [5..29]).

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


def ed_add(P, Q, a, d, p):
    x1, y1 = P
    x2, y2 = Q
    eps = (d * x1 * x2 * y1 * y2) % p
    d1 = (1 + eps) % p
    d2 = (1 - eps) % p
    if d1 == 0 or d2 == 0:
        return None
    x3 = ((x1 * y2 + y1 * x2) * pow(d1, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(d2, -1, p)) % p
    return (x3, y3)


def ed_neg(P, p):
    return ((-P[0]) % p, P[1])


def weier_add(P, Q, a2, a4, p):
    """Exact Mathlib WeierstrassCurve.Affine addition on Y^2 = X^3 + a2*X^2 + a4*X."""
    if P is None:
        return Q
    if Q is None:
        return P
    X1, Y1 = P
    X2, Y2 = Q
    if X1 == X2:
        if (Y1 + Y2) % p == 0:
            return None
        L = ((3 * X1 * X1 + 2 * a2 * X1 + a4) * pow((2 * Y1) % p, -1, p)) % p
    else:
        L = ((Y2 - Y1) * pow((X2 - X1) % p, -1, p)) % p
    X3 = (L * L - a2 - X1 - X2) % p
    Y3 = (L * (X1 - X3) - Y1) % p
    return (X3, Y3)


def main() -> None:
    primes = [p for p in range(5, 30) if is_prime(p)]
    violations = 0

    curves_checked = 0
    disc_checks = 0
    bijection_point_checks = 0
    completeness_pair_checks = 0
    closure_pair_checks = 0
    hom_pair_checks = 0
    assoc_triple_checks = 0

    for p in primes:
        sqs = sorted({(x * x) % p for x in range(1, p)})
        nsqs = [x for x in range(1, p) if x not in sqs]
        # Up to 2 nonzero square a values and 2 nonsquare d values per prime
        a_list = sqs[:2]
        d_list = nsqs[:2]

        for a in a_list:
            for d in d_list:
                curves_checked += 1
                a2 = (2 * (a + d)) % p
                a4 = pow((a - d) % p, 2, p)
                disc = (256 * a * d * pow((a - d) % p, 4, p)) % p
                disc_checks += 1
                if disc == 0:
                    violations += 1

                # Enumerate all affine points on E_{a,d} and all points on W_{a,d}
                ed_pts = []
                for x in range(p):
                    x2 = (x * x) % p
                    for y in range(p):
                        y2 = (y * y) % p
                        if (a * x2 + y2 - 1 - d * x2 * y2) % p == 0:
                            ed_pts.append((x, y))

                w_pts = [None]
                for X in range(p):
                    rhs = (X * X * X + a2 * X * X + a4 * X) % p
                    for Y in range(p):
                        if (Y * Y) % p == rhs:
                            w_pts.append((X, Y))

                if len(ed_pts) != len(w_pts):
                    violations += 1

                def phi(P):
                    x, y = P
                    if x == 0:
                        return None if y == 1 else (0, 0)
                    X = ((a - d) * (1 + y) * pow((1 - y) % p, -1, p)) % p
                    Y = (2 * X * pow(x, -1, p)) % p
                    return (X, Y)

                def inv_phi(Q):
                    if Q is None:
                        return (0, 1)
                    X, Y = Q
                    if X == 0:
                        return (0, p - 1)
                    x = (2 * X * pow(Y, -1, p)) % p
                    y = ((X - (a - d)) * pow((X + (a - d)) % p, -1, p)) % p
                    return (x, y)

                w_set = set(w_pts)
                ed_set = set(ed_pts)

                # Verify bijection and Y != 0, X + (a-d) != 0 on W_{a,d} for X != 0
                for P in ed_pts:
                    bijection_point_checks += 1
                    Q = phi(P)
                    if Q not in w_set or inv_phi(Q) != P:
                        violations += 1
                    if ed_add(ed_neg(P, p), P, a, d, p) != (0, 1):
                        violations += 1
                    if ed_add((0, 1), P, a, d, p) != P:
                        violations += 1

                for Q in w_pts:
                    if Q is not None and Q[0] != 0:
                        if Q[1] == 0 or (Q[0] + a - d) % p == 0:
                            violations += 1
                    P = inv_phi(Q)
                    if P not in ed_set or phi(P) != Q:
                        violations += 1

                # Exhaustive completeness, closure, commutativity, and isomorphism over all pairs (P, Q)
                for P in ed_pts:
                    phiP = phi(P)
                    for Q in ed_pts:
                        completeness_pair_checks += 1
                        R = ed_add(P, Q, a, d, p)
                        if R is None:
                            violations += 1
                            continue
                        closure_pair_checks += 1
                        if R not in ed_set:
                            violations += 1
                        hom_pair_checks += 1
                        if phi(R) != weier_add(phiP, phi(Q), a2, a4, p):
                            violations += 1

                # Direct associativity triple checks on deterministic sample of up to 6 points
                sample = ed_pts[:6]
                for P in sample:
                    for Q in sample:
                        PQ = ed_add(P, Q, a, d, p)
                        for R in sample:
                            assoc_triple_checks += 1
                            lhs = ed_add(PQ, R, a, d, p)
                            rhs = ed_add(P, ed_add(Q, R, a, d, p), a, d, p)
                            if lhs != rhs:
                                violations += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "curves_checked": curves_checked,
        "disc_checks": disc_checks,
        "bijection_point_checks": bijection_point_checks,
        "completeness_pair_checks": completeness_pair_checks,
        "closure_pair_checks": closure_pair_checks,
        "hom_pair_checks": hom_pair_checks,
        "assoc_triple_checks": assoc_triple_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7817 Complete Twisted Edwards verifier: F_p (p in [5..29]).")
    print(
        f"curves={curves_checked} bij_pts={bijection_point_checks} "
        f"hom_pairs={hom_pair_checks} assoc_triples={assoc_triple_checks} "
        f"violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

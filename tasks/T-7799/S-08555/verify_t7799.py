#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-7799:
3-torsion division polynomial psi_3(x), inflection-point characterization 3*P = O,
separability/coprimality Bezout identities, and |E[3]| in {1, 3, 9} across
all nonsingular short Weierstrass curves E : y^2 = x^3 + a*x + b over F_p
for primes p in [5..29].

Pure arithmetic geometry; no named cryptographic curves and no ECDLP claims.
Emits flat, timing-free ECDLP_RESULT_JSON.
"""
import json


def poly_trim(c, p):
    out = [x % p for x in c]
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_add(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b):
            out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_deriv(a, p):
    if len(a) <= 1:
        return []
    return poly_trim([(i * a[i]) % p for i in range(1, len(a))], p)


def poly_eval(c, x, p):
    acc = 0
    for coef in reversed(c):
        acc = (acc * x + coef) % p
    return acc


def ec_add(P, Q, a, p):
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


def ec_mul3(P, a, p):
    P2 = ec_add(P, P, a, p)
    return ec_add(P2, P, a, p)


def main():
    primes = [5, 7, 11, 13, 17, 19, 23, 29]
    curves_checked = 0
    points_checked = 0
    three_torsion_points_total = 0
    deg_checks = 0
    deriv_checks = 0
    bezout_f_checks = 0
    bezout_deriv_checks = 0
    disjoint_root_checks = 0
    inflection_checks = 0
    order_3_checks = 0
    card_1_count = 0
    card_3_count = 0
    card_9_count = 0
    max_psi3_roots = 0
    violations = 0

    for p in primes:
        # Precompute square roots mod p
        sq_map = {}
        for y in range(p):
            sq_map.setdefault((y * y) % p, []).append(y)

        for a in range(p):
            a3_4 = (4 * a * a * a) % p
            for b in range(p):
                delta = (a3_4 + 27 * b * b) % p
                if delta == 0:
                    continue
                curves_checked += 1

                # f(X) = b + a*X + 0*X^2 + 1*X^3
                f_poly = poly_trim([b, a, 0, 1], p)
                # psi3(X) = -a^2 + 12*b*X + 6*a*X^2 + 0*X^3 + 3*X^4
                psi3 = poly_trim([(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3], p)

                # 1. Degree == 4
                deg_checks += 1
                if len(psi3) - 1 != 4:
                    violations += 1

                # 2. Formal derivative == 12 * f(X)
                deriv_checks += 1
                d_psi3 = poly_deriv(psi3, p)
                expected_d = poly_mul([12 % p], f_poly, p)
                if d_psi3 != expected_d:
                    violations += 1

                # 3. Exact Bezout identity U * psi3 + V * f = delta
                U = poly_trim([(-4 * a) % p, 0, (-3) % p], p)
                V = poly_trim([(27 * b) % p, (21 * a) % p, 0, 9 % p], p)
                lhs_f = poly_add(poly_mul(U, psi3, p), poly_mul(V, f_poly, p), p)
                bezout_f_checks += 1
                if lhs_f != [delta]:
                    violations += 1

                # 4. Derivative Bezout identity (12*U)*psi3 + V*psi3' = 12*delta
                lhs_d = poly_add(
                    poly_mul(poly_mul([12 % p], U, p), psi3, p),
                    poly_mul(V, d_psi3, p),
                    p,
                )
                bezout_deriv_checks += 1
                if lhs_d != [(12 * delta) % p]:
                    violations += 1

                # 5. Root disjointness between psi3 and f_poly + root bound <= 4
                psi3_roots = [x for x in range(p) if poly_eval(psi3, x, p) == 0]
                if len(psi3_roots) > max_psi3_roots:
                    max_psi3_roots = len(psi3_roots)
                if len(psi3_roots) > 4:
                    violations += 1
                disjoint_root_checks += 1
                for x in psi3_roots:
                    if poly_eval(f_poly, x, p) == 0:
                        violations += 1
                    if poly_eval(d_psi3, x, p) == 0:
                        violations += 1

                # 6. Exhaustive check over all affine points P in E(F_p)
                e3_count = 1  # point at infinity O
                for x in range(p):
                    rhs = (x * x * x + a * x + b) % p
                    ys = sq_map.get(rhs)
                    if not ys:
                        continue
                    psi_zero = (poly_eval(psi3, x, p) == 0)
                    for y in ys:
                        P = (x, y)
                        points_checked += 1
                        is_3tors = (ec_mul3(P, a, p) is None)
                        inflection_checks += 1
                        expected_3tors = (y != 0) and psi_zero
                        if is_3tors != expected_3tors or is_3tors != psi_zero:
                            violations += 1
                        if is_3tors:
                            e3_count += 1
                            order_3_checks += 1
                            # Verify exact order 3 (P != O and 2*P != O)
                            if ec_add(P, P, a, p) is None:
                                violations += 1

                three_torsion_points_total += e3_count
                if e3_count == 1:
                    card_1_count += 1
                elif e3_count == 3:
                    card_3_count += 1
                elif e3_count == 9:
                    card_9_count += 1
                else:
                    violations += 1

    res = {
        "ok": violations == 0,
        "violations": violations,
        "primes_count": len(primes),
        "prime_min": primes[0],
        "prime_max": primes[-1],
        "curves_checked": curves_checked,
        "points_checked": points_checked,
        "deg_checks": deg_checks,
        "deriv_checks": deriv_checks,
        "bezout_f_checks": bezout_f_checks,
        "bezout_deriv_checks": bezout_deriv_checks,
        "disjoint_root_checks": disjoint_root_checks,
        "inflection_checks": inflection_checks,
        "order_3_checks": order_3_checks,
        "three_torsion_points_total": three_torsion_points_total,
        "card_1_count": card_1_count,
        "card_3_count": card_3_count,
        "card_9_count": card_9_count,
        "all_three_cardinalities_realized": (card_1_count > 0 and card_3_count > 0 and card_9_count > 0),
        "max_psi3_roots_observed": max_psi3_roots,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7799 3-torsion division polynomial verifier: synthetic curves over F_p (p in [5..29]).")
    print(f"curves={curves_checked} points={points_checked} card_1={card_1_count} "
          f"card_3={card_3_count} card_9={card_9_count} violations={violations}")
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7786 good-reduction homomorphism,
torsion injectivity, and gcd torsion-order certification on synthetic curves."""
from fractions import Fraction
import json
import math


def ec_add_q(P, Q, a, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == -y2:
            return None
        lam = (3 * x1 * x1 + a) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = -(lam * (x3 - x1) + y1)
    if y3 * y3 != x3 ** 3 + a * x3 + b:
        raise AssertionError("point addition left curve")
    return (x3, y3)


def ec_add_fp(P, Q, a, b, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (-(lam * (x3 - x1) + y1)) % p
    if (y3 * y3 - (x3 ** 3 + a * x3 + b)) % p != 0:
        raise AssertionError("modular point left curve")
    return (x3, y3)


def red_p(P, p):
    if P is None:
        return None
    x, y = P
    if x.denominator % p == 0:
        if y.denominator % p == 0:
            # For good odd reduction p, y must still be integral at p when x
            # is non-integral? Actually both denominators may share p; use
            # direct rational reduction if both den divisible p is E_1 kernel.
            return None
        return None
    if y.denominator % p == 0:
        raise AssertionError("y has pole while x is integral")
    xm = (x.numerator * pow(x.denominator, p - 2, p)) % p
    ym = (y.numerator * pow(y.denominator, p - 2, p)) % p
    return (xm, ym)


def count_fp(a, b, p):
    squares = [0] * p
    for y in range(p):
        squares[(y * y) % p] += 1
    total = 1
    for x in range(p):
        total += squares[(x ** 3 + a * x + b) % p]
    return total


def generate_subgroup(gens, a, b, limit=20):
    pts = [None]
    seen = {None}
    queue = [None]
    while queue and len(pts) < limit:
        cur = queue.pop(0)
        for g in gens:
            nxt = ec_add_q(cur, g, a, b)
            if nxt not in seen:
                seen.add(nxt)
                pts.append(nxt)
                queue.append(nxt)
    return pts


def vp_int(n, p):
    assert n != 0
    n = abs(n)
    e = 0
    while n % p == 0:
        n //= p
        e += 1
    return e


def main():
    # Synthetic curves covering all requested torsion structures:
    # trivial, Z/2, Z/3, Z/2xZ/2, Z/6, Z/7, plus infinite-order points.
    curves = [
        (0, -2, [], 1, (Fraction(3), Fraction(5)), "trivial"),
        (1, 0, [(Fraction(0), Fraction(0))], 2, None, "Z2"),
        (0, 4, [(Fraction(0), Fraction(2))], 3, None, "Z3"),
        (-1, 0, [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))], 4, None, "Z2xZ2"),
        (0, 1, [(Fraction(2), Fraction(3))], 6, None, "Z6"),
        (-43, 166, [(Fraction(3), Fraction(8))], 7, None, "Z7"),
    ]
    ok_primes = [3, 5, 7, 11, 13, 17, 19, 23]
    violations = 0
    curves_checked = 0
    good_prime_pairs = 0
    hom_checks = 0
    ker_add_checks = 0
    tors_inj_checks = 0
    divisibility_checks = 0
    gcd_exact_certifications = 0
    formal_group_checks = 0

    for a, b, gens, expected_order, inf_pt, label in curves:
        curves_checked += 1
        disc = 4 * a ** 3 + 27 * b ** 2
        if disc == 0:
            violations += 1
        tors = generate_subgroup(gens, a, b, limit=16)
        if len(tors) != expected_order:
            violations += 1
        test_pts = list(tors)
        if inf_pt is not None:
            cur = inf_pt
            for _ in range(4):
                if cur not in test_pts:
                    test_pts.append(cur)
                cur = ec_add_q(cur, inf_pt, a, b)
        good_ps = [p for p in ok_primes if disc % p != 0]
        fp_counts = {}
        for p in good_ps:
            good_prime_pairs += 1
            cnt = count_fp(a, b, p)
            fp_counts[p] = cnt
            reduced = [red_p(P, p) for P in tors]
            if len(set(reduced)) != len(tors):
                violations += 1
            tors_inj_checks += 1
            if cnt % len(tors) != 0:
                violations += 1
            divisibility_checks += 1
            for P in test_pts:
                for Q in test_pts:
                    R = ec_add_q(P, Q, a, b)
                    if red_p(R, p) != ec_add_fp(red_p(P, p), red_p(Q, p), a, b, p):
                        violations += 1
                    hom_checks += 1
                    if P is not None and Q is not None:
                        if P[0].denominator % p == 0 or Q[0].denominator % p == 0:
                            ker_add_checks += 1
        g_all = 0
        for p in good_ps:
            g_all = math.gcd(g_all, fp_counts[p])
        if g_all % expected_order != 0:
            violations += 1
        if g_all == expected_order:
            gcd_exact_certifications += 1
        if inf_pt is not None:
            P2 = ec_add_q(inf_pt, inf_pt, a, b)
            if P2 is not None:
                t = math.isqrt(P2[0].denominator)
                if t * t != P2[0].denominator or t ** 3 != P2[1].denominator:
                    violations += 1
                for p in good_ps:
                    if t % p == 0:
                        e = vp_int(t, p)
                        P4 = ec_add_q(P2, P2, a, b)
                        z2 = P2[0] / P2[1]
                        z4 = P4[0] / P4[1]
                        diff = z2 + z2 - z4
                        if diff.denominator % p == 0 or (diff != 0 and vp_int(diff.numerator, p) < 5 * e):
                            violations += 1
                        formal_group_checks += 1

    out = {
        "ok": violations == 0,
        "all_passed": violations == 0,
        "violations": violations,
        "task_id": "T-7786",
        "curves_checked": curves_checked,
        "good_prime_pairs": good_prime_pairs,
        "hom_checks": hom_checks,
        "ker_add_checks": ker_add_checks,
        "tors_inj_checks": tors_inj_checks,
        "divisibility_checks": divisibility_checks,
        "gcd_exact_certifications": gcd_exact_certifications,
        "formal_group_checks": formal_group_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print("T-7786 verifier: flat scalar JSON; synthetic curves only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

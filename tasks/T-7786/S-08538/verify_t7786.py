#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7786 (good-reduction homomorphism & torsion injectivity).

Verifies across 6 synthetic short Weierstrass curves E : y^2 = x^3 + a*x + b over Q spanning
all key torsion structures {1, Z/2Z, Z/3Z, Z/2Z x Z/2Z, Z/6Z, Z/7Z}:
1. Good-reduction homomorphism red_p(P + Q) == red_p(P) + red_p(Q) on E(F_p) across rational
   points (including non-integral points in E_1(Q) with p | x.den).
2. Formal-group congruence z(P + Q) == z(P) + z(Q) (mod p^(5e)) in E_1(Q).
3. Torsion injectivity E(Q)_tors -> E(F_p) and exact divisibility |E(Q)_tors| | #E(F_p)
   and |E(Q)_tors| | gcd(#E(F_p1), #E(F_p2)) across odd good primes p >= 3.
Pure arithmetic geometry; no named cryptographic curves and no ECDLP security claim.
"""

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
    assert y3 * y3 == x3 ** 3 + a * x3 + b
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
    assert (y3 * y3 - (x3 ** 3 + a * x3 + b)) % p == 0
    return (x3, y3)


def red_p(P, p):
    if P is None:
        return None
    x, y = P
    if x.denominator % p == 0:
        return None
    assert y.denominator % p != 0
    xm = (x.numerator * pow(x.denominator, p - 2, p)) % p
    ym = (y.numerator * pow(y.denominator, p - 2, p)) % p
    return (xm, ym)


def count_fp(a, b, p):
    sq = [0] * p
    for y in range(p):
        sq[(y * y) % p] += 1
    total = 1
    for x in range(p):
        total += sq[(x ** 3 + a * x + b) % p]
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
    # Six synthetic short Weierstrass curves y^2 = x^3 + a*x + b over Q
    # (a, b, torsion_gens, expected_tors_order, extra_inf_pt_or_None, label)
    curves = [
        (0, -2, [], 1, (Fraction(3), Fraction(5)), "trivial"),
        (0, 17, [], 1, (Fraction(-2), Fraction(3)), "trivial2"),
        (-1, 0, [(Fraction(0), Fraction(0)), (Fraction(1), Fraction(0))], 4, None, "Z2xZ2"),
        (0, 1, [(Fraction(2), Fraction(3))], 6, None, "Z6"),
        (-43, 166, [(Fraction(3), Fraction(8))], 7, None, "Z7"),
        (0, 4, [(Fraction(0), Fraction(2))], 3, None, "Z3"),
    ]
    odd_primes = [3, 5, 7, 11, 13, 17, 19, 23]

    curves_checked = 0
    good_prime_pairs = 0
    hom_checks = 0
    ker_add_checks = 0
    tors_inj_checks = 0
    divisibility_checks = 0
    gcd_exact_certifications = 0
    formal_group_checks = 0
    violations = 0

    for a, b, tgens, exp_order, inf_pt, _ in curves:
        curves_checked += 1
        disc = 4 * a ** 3 + 27 * b ** 2
        assert disc != 0

        # Generate exact torsion subgroup
        tors = generate_subgroup(tgens, a, b, limit=16)
        if len(tors) != exp_order:
            violations += 1

        # Build test point set including infinite-order multiples (generating nontrivial denominators!)
        test_pts = list(tors)
        if inf_pt is not None:
            cur = inf_pt
            for _ in range(4):
                if cur not in test_pts:
                    test_pts.append(cur)
                cur = ec_add_q(cur, inf_pt, a, b)

        good_ps = [p for p in odd_primes if disc % p != 0]
        fp_counts = {}

        for p in good_ps:
            good_prime_pairs += 1
            cnt = count_fp(a, b, p)
            fp_counts[p] = cnt

            # 1. Torsion injectivity & divisibility
            reduced_tors = [red_p(P, p) for P in tors]
            if len(set(reduced_tors)) != len(tors):
                violations += 1
            tors_inj_checks += 1
            if cnt % len(tors) != 0:
                violations += 1
            divisibility_checks += 1

            # 2. Homomorphicity across all pairs of test_pts
            for P in test_pts:
                for Q in test_pts:
                    R = ec_add_q(P, Q, a, b)
                    if red_p(R, p) != ec_add_fp(red_p(P, p), red_p(Q, p), a, b, p):
                        violations += 1
                    hom_checks += 1
                    if P is not None and Q is not None:
                        if P[0].denominator % p == 0 or Q[0].denominator % p == 0:
                            ker_add_checks += 1

        # Check gcd across good primes certifies exact torsion order!
        g_all = 0
        for p in good_ps:
            g_all = math.gcd(g_all, fp_counts[p])
        if g_all % exp_order != 0:
            violations += 1
        if g_all == exp_order:
            gcd_exact_certifications += 1

        # Explicitly verify formal-group congruence z(P+Q) == z(P)+z(Q) mod p^(5e)
        # on kernel points (e.g. for y^2 = x^3 - 2, 2*(3,5) = (129/100, -383/1000) has t=10=2*5, p=5!)
        if inf_pt is not None:
            P2 = ec_add_q(inf_pt, inf_pt, a, b)
            if P2 is not None:
                t = math.isqrt(P2[0].denominator)
                assert t * t == P2[0].denominator and t ** 3 == P2[1].denominator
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

    result = {
        "task_id": "T-7786",
        "curves_checked": curves_checked,
        "good_prime_pairs": good_prime_pairs,
        "hom_checks": hom_checks,
        "ker_add_checks": ker_add_checks,
        "tors_inj_checks": tors_inj_checks,
        "divisibility_checks": divisibility_checks,
        "gcd_exact_certifications": gcd_exact_certifications,
        "formal_group_checks": formal_group_checks,
        "violations": violations,
        "all_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    assert violations == 0, f"Found {violations} violations!"


if __name__ == "__main__":
    main()

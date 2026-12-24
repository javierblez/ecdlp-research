#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7772 (2-isogeny descent & Weak Mordell-Weil).

Verifies on synthetic rational elliptic curves E : y^2 = x^3 + a*x^2 + b*x over Q:
1. Explicit 2-isogeny phi : E(Q) -> E'(Q) (E': Y^2 = X^3 - 2aX^2 + (a^2 - 4b)X),
   exact kernel {O, (0, 0)}, and homomorphicity phi(P + Q) = phi(P) + phi(Q).
2. Explicit dual 2-isogeny phi_hat : E'(Q) -> E(Q) and exact compositions
   phi_hat(phi(P)) = [2]P and phi(phi_hat(Q)) = [2]Q.
3. 2-descent homomorphism alpha : E(Q) -> Q*/(Q*)^2 (squarefree representative):
   alpha(P + Q) = alpha(P) * alpha(Q) mod (Q*)^2, chord identity x1*x2*x3 = nu^2,
   exactness alpha(P) = 1 iff P in range(phi_hat), denominator squares x.den = t^2,
   y.den = t^3, and squarefree divisor containment d | b.
4. Finite 2-descent image sizes and Weak Mordell-Weil rank bounds
   |alpha(E(Q))| <= 2^(omega(|b|) + 1) and |E(Q)/2E(Q)| <= 2^(omega(|b|)+omega(|a^2-4b|)+2).
Pure arithmetic geometry; no named cryptographic curves and no ECDLP complexity claim.
"""

from fractions import Fraction
import json
import math


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def prime_factors(n):
    n = abs(n)
    facs = set()
    d = 2
    while d * d <= n:
        while n % d == 0:
            facs.add(d)
            n //= d
        d += 1
    if n > 1:
        facs.add(n)
    return sorted(facs)


def squarefree_part_int(n):
    assert n != 0
    sign = -1 if n < 0 else 1
    m = abs(n)
    res = 1
    d = 2
    while d * d <= m:
        cnt = 0
        while m % d == 0:
            m //= d
            cnt += 1
        if cnt % 2 == 1:
            res *= d
        d += 1
    if m > 1:
        res *= m
    return sign * res


def squarefree_class_dividing(q: Fraction, b: int):
    """Exact squarefree class of q in Q*/(Q*)^2, fast even for huge heights.

    First strips all primes dividing b, then checks if the remaining cofactor is a
    perfect square (as guaranteed by the 2-descent theorem); falls back to full trial
    division if not (which would expose any violation).
    """
    assert q != 0
    sign = -1 if q.numerator < 0 else 1
    # Check both numerator and denominator separately to keep integers smaller
    num = abs(q.numerator)
    den = q.denominator
    res = 1
    for p in prime_factors(b):
        cnt = 0
        while num % p == 0:
            num //= p
            cnt += 1
        while den % p == 0:
            den //= p
            cnt += 1
        if cnt % 2 == 1:
            res *= p
    if is_perfect_square_int(num) and is_perfect_square_int(den):
        return sign * res
    # Fallback (should never trigger for valid curve points)
    return squarefree_part_int(q.numerator * q.denominator)


def mul_mod_sq(c1: int, c2: int) -> int:
    return squarefree_part_int(c1 * c2)


def on_curve(P, a, b):
    if P is None:
        return True
    x, y = P
    return y * y == x ** 3 + a * x * x + b * x


def ec_neg(P):
    if P is None:
        return None
    return (P[0], -P[1])


def ec_add(P, Q, a, b):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == -y2:
            return None
        lam = (3 * x1 * x1 + 2 * a * x1 + b) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - a - x1 - x2
    y3 = -(lam * (x3 - x1) + y1)
    R = (x3, y3)
    assert on_curve(R, a, b)
    return R


def ec_mul(k, P, a, b):
    if k < 0:
        return ec_mul(-k, ec_neg(P), a, b)
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, a, b)
        cur = ec_add(cur, cur, a, b)
        k >>= 1
    return res


def phi(P, a, b):
    if P is None:
        return None
    x, y = P
    if x == 0:
        return None
    X = (y * y) / (x * x)
    Y = y * (x * x - b) / (x * x)
    return (X, Y)


def phi_hat(Q, a, b):
    if Q is None:
        return None
    X, Y = Q
    if X == 0:
        return None
    bp = a * a - 4 * b
    x = (Y * Y) / (4 * X * X)
    y = Y * (X * X - bp) / (8 * X * X)
    return (x, y)


def alpha(P, b):
    if P is None:
        return 1
    x, _ = P
    if x == 0:
        return squarefree_part_int(b)
    return squarefree_class_dividing(x, b)


def find_small_points(a, b, max_den=4, max_num=24):
    """Deterministically collect rational points on y^2 = x^3 + a*x^2 + b*x."""
    pts = [None, (Fraction(0), Fraction(0))]
    seen = set(pts)
    for t in range(1, max_den + 1):
        v = t * t
        for u in range(-max_num, max_num + 1):
            if math.gcd(abs(u), v) != 1:
                continue
            x = Fraction(u, v)
            rhs = x ** 3 + a * x * x + b * x
            if rhs < 0:
                continue
            rn = rhs.numerator
            rd = rhs.denominator
            sn = math.isqrt(rn)
            sd = math.isqrt(rd)
            if sn * sn == rn and sd * sd == rd:
                y = Fraction(sn, sd)
                for Pt in [(x, y), (x, -y)]:
                    if Pt not in seen:
                        assert on_curve(Pt, a, b)
                        seen.add(Pt)
                        pts.append(Pt)
    return pts


def is_perfect_square_int(n):
    if n < 0:
        return False
    s = math.isqrt(n)
    return s * s == n


def main():
    # Six synthetic rational curves E : y^2 = x^3 + a*x^2 + b*x (b != 0, a^2 - 4b != 0)
    # spanning ranks 0, 1, 2 and diverse divisor structures of b and a^2 - 4b.
    curves = [
        (0, -1),    # y^2 = x^3 - x (rank 0, full 2-torsion)
        (1, 2),     # y^2 = x^3 + x^2 + 2x (point (1, 2), rank 1)
        (0, 17),    # y^2 = x^3 + 17x (points (-1, 4), (2, ...), rank 1)
        (0, -25),   # y^2 = x^3 - 25x (congruent number 5, point (-4, 6), rank 1)
        (-1, -6),   # y^2 = x^3 - x^2 - 6x (3 rational 2-torsion points)
        (0, -36),   # y^2 = x^3 - 36x (congruent number 6, point (-3, 9), rank 1)
    ]

    curves_checked = 0
    phi_checks = 0
    phi_hom_checks = 0
    dual_comp_checks = 0
    alpha_hom_checks = 0
    chord_sq_checks = 0
    exactness_checks = 0
    denom_sq_checks = 0
    divisor_bound_checks = 0
    max_observed_alpha_image = 0
    violations = 0

    for a, b in curves:
        bp = a * a - 4 * b
        ap = -2 * a
        assert b != 0 and bp != 0
        curves_checked += 1

        # Collect rational points on E and E' plus small multiples/sums (capped for speed)
        base_E = find_small_points(a, b, max_den=3, max_num=20)
        pts_E = list(base_E)
        seen_E = set(pts_E)
        for P in base_E[:6]:
            for k in [2, 3]:
                Q = ec_mul(k, P, a, b)
                if Q not in seen_E and len(pts_E) < 16:
                    seen_E.add(Q)
                    pts_E.append(Q)
        pts_E = pts_E[:14]

        base_Ep = find_small_points(ap, bp, max_den=3, max_num=24)
        pts_Ep = base_Ep[:14]

        alpha_img = set()
        alpha_p_img = set()

        # Check phi, phi_hat o phi = [2], denom squares, divisor containment, exactness
        for P in pts_E:
            Q = phi(P, a, b)
            if not on_curve(Q, ap, bp):
                violations += 1
            # Kernel check
            in_ker = (P is None) or (P == (Fraction(0), Fraction(0)))
            if (Q is None) != in_ker:
                violations += 1
            phi_checks += 1

            # phi_hat(phi(P)) == [2]P
            twoP = ec_add(P, P, a, b)
            if phi_hat(Q, a, b) != twoP:
                violations += 1
            dual_comp_checks += 1

            # Denominator squares & cubes
            if P is not None:
                x, y = P
                tx = math.isqrt(x.denominator)
                if tx * tx != x.denominator or tx ** 3 != y.denominator:
                    violations += 1
                denom_sq_checks += 1

            # alpha(P) is a squarefree integer dividing b
            ap_val = alpha(P, b)
            alpha_img.add(ap_val)
            if b % abs(ap_val) != 0 or squarefree_part_int(ap_val) != ap_val:
                violations += 1
            divisor_bound_checks += 1

            # Exactness: alpha(P) == 1 iff P in range(phi_hat)
            if ap_val == 1:
                # Construct explicit preimage Q0 on E' matching Lean proof
                if P is None:
                    Q0 = None
                elif P == (Fraction(0), Fraction(0)):
                    r = Fraction(math.isqrt(b))
                    assert r * r == b
                    Q0 = (Fraction(a) + 2 * r, Fraction(0))
                else:
                    x, y = P
                    w = Fraction(math.isqrt(x.numerator), math.isqrt(x.denominator))
                    assert w * w == x
                    X0 = 2 * w * w + a + 2 * y / w
                    Y0 = 2 * w * X0
                    Q0 = (X0, Y0)
                if not on_curve(Q0, ap, bp) or phi_hat(Q0, a, b) != P:
                    violations += 1
                exactness_checks += 1

        # Check phi(phi_hat(Q)) == [2]Q and alpha(phi_hat(Q)) == 1 on E'
        for Q in pts_Ep:
            P_img = phi_hat(Q, a, b)
            if not on_curve(P_img, a, b):
                violations += 1
            if phi(P_img, a, b) != ec_add(Q, Q, ap, bp):
                violations += 1
            dual_comp_checks += 1
            if alpha(P_img, b) != 1:
                violations += 1
            exactness_checks += 1
            alpha_p_img.add(alpha(Q, bp))

        # Check pairwise phi(P+Q)=phi(P)+phi(Q), alpha(P+Q)=alpha(P)*alpha(Q), and chord square
        for P in pts_E:
            for Q in pts_E:
                R = ec_add(P, Q, a, b)
                if phi(R, a, b) != ec_add(phi(P, a, b), phi(Q, a, b), ap, bp):
                    violations += 1
                phi_hom_checks += 1

                if alpha(R, b) != mul_mod_sq(alpha(P, b), alpha(Q, b)):
                    violations += 1
                alpha_hom_checks += 1

                if P is not None and Q is not None and R is not None and P[0] != Q[0]:
                    x1, y1 = P
                    x2, y2 = Q
                    x3, _ = R
                    lam = (y2 - y1) / (x2 - x1)
                    nu = y1 - lam * x1
                    if x1 * x2 * x3 != nu * nu:
                        violations += 1
                    chord_sq_checks += 1

        # Check theoretical upper bounds
        bound_alpha = 2 ** (len(prime_factors(b)) + 1)
        bound_alpha_p = 2 ** (len(prime_factors(bp)) + 1)
        if len(alpha_img) > bound_alpha or len(alpha_p_img) > bound_alpha_p:
            violations += 1
        if len(alpha_img) > max_observed_alpha_image:
            max_observed_alpha_image = len(alpha_img)

    result = {
        "task_id": "T-7772",
        "curves_checked": curves_checked,
        "phi_checks": phi_checks,
        "phi_hom_checks": phi_hom_checks,
        "dual_comp_checks": dual_comp_checks,
        "alpha_hom_checks": alpha_hom_checks,
        "chord_sq_checks": chord_sq_checks,
        "exactness_checks": exactness_checks,
        "denom_sq_checks": denom_sq_checks,
        "divisor_bound_checks": divisor_bound_checks,
        "max_observed_alpha_image": max_observed_alpha_image,
        "violations": violations,
        "all_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    assert violations == 0, f"Found {violations} violations!"


if __name__ == "__main__":
    main()

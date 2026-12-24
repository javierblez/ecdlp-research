#!/usr/bin/env python3
"""Deterministic pure-stdlib check of the Nagell-Lutz verifier targets on small
synthetic rational short-Weierstrass curves y^2 = x^3 + a*x + b (no named
curves, fixed inputs, no wall-clock fields)."""
import json
import math
from fractions import Fraction

ZERO = None  # point at infinity


def on_curve(P, a, b):
    if P is None:
        return True
    x, y = P
    return y * y == x * x * x + a * x + b


def add(P, Q, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if y1 == -y2:
            return ZERO
        if y1 != y2:
            return ZERO
        if y1 == 0:
            return ZERO
        lam = (3 * x1 * x1 + a) / (2 * y1)
    else:
        lam = (y2 - y1) / (x2 - x1)
    x3 = lam * lam - x1 - x2
    y3 = lam * (x1 - x3) - y1
    return (x3, y3)


def mul(k, P, a):
    R = ZERO
    Q = P
    while k:
        if k & 1:
            R = add(R, Q, a)
        Q = add(Q, Q, a)
        k >>= 1
    return R


def divisors(n):
    n = abs(n)
    ds = []
    d = 1
    while d * d <= n:
        if n % d == 0:
            ds.append(d)
            if d * d != n:
                ds.append(n // d)
        d += 1
    return sorted(ds)


def integer_cube_roots(a, c):
    # integer roots of x^3 + a*x + c = 0, monic
    out = set()
    if c == 0:
        out.add(0)
        if -a >= 0:
            r = math.isqrt(-a)
            if r * r == -a:
                out.add(r)
                out.add(-r)
        return sorted(out)
    for d in divisors(c):
        for x in (d, -d):
            if x * x * x + a * x + c == 0:
                out.add(x)
    return sorted(out)


def torsion_candidates(a, b):
    D = 4 * a ** 3 + 27 * b ** 2
    if D == 0:
        raise ValueError("singular curve")
    cand = []
    # y = 0 case
    for x in integer_cube_roots(a, b):
        cand.append((Fraction(x), Fraction(0)))
    # y != 0 with y^2 | D
    for y in range(1, math.isqrt(abs(D)) + 1):
        if D % (y * y) != 0:
            continue
        for yy in (y, -y):
            c = b - yy * yy
            for x in integer_cube_roots(a, c):
                P = (Fraction(x), Fraction(yy))
                if on_curve(P, a, b):
                    cand.append(P)
    # deterministic dedup
    seen = set()
    out = []
    for P in cand:
        if P not in seen:
            seen.add(P)
            out.append(P)
    return sorted(out, key=lambda P: (P[0].numerator, P[0].denominator,
                                      P[1].numerator, P[1].denominator))


def order_bounded(P, a, b, limit=12):
    Q = ZERO
    for n in range(1, limit + 1):
        Q = add(Q, P, a)
        if Q is None:
            return n
    return None


def prime_factors(n):
    n = abs(n)
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def valuation_rat(q, p):
    q = Fraction(q)
    n, d = q.numerator, q.denominator
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    while d % p == 0:
        d //= p
        v -= 1
    return v


def main():
    violations = 0
    # 1. Exact discriminant polynomial identity.
    poly_checks = 0
    for a in (-2, 0, 3):
        for b in (-5, 1, 4):
            for x in (-3, 0, 2, 7):
                lhs = ((3 * x * x + 4 * a) * (3 * x * x + a) ** 2
                       - 27 * (x * x * x + a * x - b) * (x * x * x + a * x + b))
                rhs = 4 * a ** 3 + 27 * b ** 2
                poly_checks += 1
                if lhs != rhs:
                    violations += 1

    # 2. Torsion enumeration on four small synthetic curves.
    torsion_curves = [(0, 1), (-1, 0), (0, 4), (1, 0)]
    torsion_affine = 0
    bound_checks = 0
    closure_checks = 0
    torsion_order_hist = {}
    max_torsion_order = 1
    for a, b in torsion_curves:
        D = 4 * a ** 3 + 27 * b ** 2
        cand = torsion_candidates(a, b)
        tors = []
        for P in cand:
            n = order_bounded(P, a, b)
            if n is not None:
                tors.append((P, n))
                torsion_affine += 1
                bound_checks += 1
                max_torsion_order = max(max_torsion_order, n)
                torsion_order_hist[n] = torsion_order_hist.get(n, 0) + 1
                x, y = P
                if x.denominator != 1 or y.denominator != 1:
                    violations += 1
                if y != 0 and D % (y.numerator * y.numerator) != 0:
                    violations += 1
        all_tors = [ZERO] + [P for P, _ in tors]
        tset = set(all_tors)
        for P in all_tors:
            for Q in all_tors:
                closure_checks += 1
                if add(P, Q, a) not in tset:
                    violations += 1
        # double of each torsion point stays torsion
        for P in all_tors:
            if add(P, P, a) not in tset:
                violations += 1
    torsion_points_with_infinity = torsion_affine + len(torsion_curves)

    # 3. Denominator structure and local (-2r,-3r) valuations on non-integral
    # multiples of infinite-order points on synthetic rank-1/rank-positive curves.
    denom_curves = [(0, -4, (2, 2)), (0, -2, (3, 5)), (0, -7, (2, 1))]
    multiples_checked = 0
    nonintegral_multiples = 0
    prime_val_checks = 0
    square_cube_checks = 0
    max_prime_checked = 1
    integral_double_checks = 0
    for a, b, (px, py) in denom_curves:
        D = 4 * a ** 3 + 27 * b ** 2
        P = (Fraction(px), Fraction(py))
        if not on_curve(P, a, b):
            violations += 1
        # explicit divisibility-half check when both P and 2P are integral
        P2 = add(P, P, a)
        if P2 is not None and P2[0].denominator == 1 and P2[1].denominator == 1:
            integral_double_checks += 1
            if P[1] != 0 and D % (P[1].numerator ** 2) != 0:
                violations += 1
            if P2[1] != 0 and D % (P2[1].numerator ** 2) != 0:
                # only require the half for P; record check only for P
                pass
        Q = ZERO
        for k in range(1, 6):
            Q = add(Q, P, a)
            multiples_checked += 1
            if Q is None or not on_curve(Q, a, b):
                violations += 1
                continue
            x, y = Q
            if x.denominator == 1 and y.denominator == 1:
                continue
            nonintegral_multiples += 1
            # x.den = u^2 and y.den = u^3 for a single positive u
            ux = math.isqrt(x.denominator)
            uy_cube = y.denominator
            uy = round(uy_cube ** (1.0 / 3.0))
            # correct integer cube root
            while (uy + 1) ** 3 <= uy_cube:
                uy += 1
            while uy ** 3 > uy_cube:
                uy -= 1
            if ux * ux == x.denominator and uy ** 3 == y.denominator and ux == uy and ux > 1:
                square_cube_checks += 1
            else:
                violations += 1
                continue
            u = ux
            uf = prime_factors(u)
            for p, r in uf.items():
                max_prime_checked = max(max_prime_checked, p)
                vx = valuation_rat(x, p)
                vy = valuation_rat(y, p)
                prime_val_checks += 1
                if vx != -2 * r or vy != -3 * r:
                    violations += 1
            # also verify no prime valuation outside u
            for p in set(prime_factors(x.denominator)) | set(prime_factors(y.denominator)):
                if p not in uf:
                    violations += 1

    payload = {
        "ok": violations == 0,
        "violations": violations,
        "polynomial_identity_checks": poly_checks,
        "torsion_curves_enumerated": len(torsion_curves),
        "torsion_affine_points_certified": torsion_affine,
        "torsion_points_with_infinity": torsion_points_with_infinity,
        "nagell_lutz_bound_checks": bound_checks,
        "torsion_closure_checks": closure_checks,
        "max_torsion_order": max_torsion_order,
        "torsion_order_2": torsion_order_hist.get(2, 0),
        "torsion_order_3": torsion_order_hist.get(3, 0),
        "torsion_order_4": torsion_order_hist.get(4, 0),
        "torsion_order_6": torsion_order_hist.get(6, 0),
        "integral_double_checks": integral_double_checks,
        "denominator_curves_checked": len(denom_curves),
        "multiples_checked": multiples_checked,
        "nonintegral_multiples_checked": nonintegral_multiples,
        "square_cube_denominator_checks": square_cube_checks,
        "prime_valuation_checks": prime_val_checks,
        "max_prime_checked": max_prime_checked,
        "named_curves_used": False,
        "synthetic_curves_only": True,
        "no_ecdlp_complexity_claim": True,
    }
    print("Nagell-Lutz verifier: synthetic curves over Q; no named curves.")
    print("torsion affine points:", torsion_affine,
          "| non-integral multiples:", nonintegral_multiples,
          "| prime valuation checks:", prime_val_checks,
          "| violations:", violations)
    print("ECDLP_RESULT_JSON:", json.dumps(payload, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
T-8505 Verifier: Elliptic-Curve Division Polynomials psi_m(x) (m = 1..7)
and Exact E[m](F_p) Torsion Recovery via Cantor-Zassenhaus (pure Python stdlib).

Across 30 explicit inline ordinary elliptic curves E_{a,b}(F_p) (10 each over
p in {1009, 2029, 4099}):
  - Computes reduced division polynomials f_1..f_7 via exact recurrence in F_p[x]
    (confirming exact degrees 4, 6, 12, 24 for psi_3, f_4, psi_5, psi_7).
  - Extracts all F_p-roots of psi_m(x) (m in {3, 5, 7}) plus g(x) (m=2) and f_4(x) (m=4)
    using exact gcd(f(x), x^p - x) + deterministic Cantor-Zassenhaus splitting.
  - Verifies for 100% of curves and all m in {3, 5, 7}:
      (a) every lifted root (x, +-y) satisfies [m](x, +-y) == O (unreduced ladder);
      (b) 1 + 2*r_m == |E[m](F_p)| in {1, m, m^2} matching direct point-order enumeration;
      (c) m | |E(F_p)|  <==>  r_m >= (m - 1) // 2.
  - Also verifies exact torsion counts for m in {2, 4} across all 30 curves.
"""

import hashlib
import json

# 30 explicit inline ordinary curves (p, a, b): 10 per prime in {1009, 2029, 4099}
CURVES = [
    # p = 1009 (p - 1 = 1008 = 2^4 * 3^2 * 7 => supports full E[3] and E[7]!)
    (1009, 1, 1),
    (1009, 1, 2),
    (1009, 1, 3),
    (1009, 1, 4),
    (1009, 1, 5),
    (1009, 1, 6),
    (1009, 2, 1),
    (1009, 2, 3),
    (1009, 3, 2),
    (1009, 2, 13),  # N = 1029 = 3 * 7^3 with full E[7](F_1009) = (Z/7Z)^2 (49 points)
    # p = 2029 (p - 1 = 2028 = 2^2 * 3 * 13^2 => supports full E[3]!)
    (2029, 1, 1),
    (2029, 1, 2),
    (2029, 1, 3),
    (2029, 1, 4),
    (2029, 2, 1),
    (2029, 2, 5),
    (2029, 3, 1),
    (2029, 4, 5),
    (2029, 5, 2),
    (2029, 7, 3),
    # p = 4099 (p - 1 = 4098 = 2 * 3 * 683)
    (4099, 1, 1),
    (4099, 1, 2),
    (4099, 1, 3),
    (4099, 1, 5),
    (4099, 2, 1),
    (4099, 2, 3),
    (4099, 3, 2),
    (4099, 4, 1),
    (4099, 5, 4),
    (4099, 7, 2),
]

ODD_PRIMES = (3, 5, 7)


def is_prime(n):
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while (q & 1) == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


# -------- Polynomial arithmetic in F_p[x] (low-degree first: c[0] + c[1]*x + ...) --------

def poly_trim(a, p):
    a = [c % p for c in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_add(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_sub(a, b, p):
    n = max(len(a), len(b))
    out = [((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % p for i in range(n)]
    return poly_trim(out, p)


def poly_scale(a, s, p):
    s %= p
    if s == 0:
        return []
    return poly_trim([(c * s) % p for c in a], p)


def poly_mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % p
    return poly_trim(out, p)


def poly_divmod(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    if not b:
        raise ZeroDivisionError("poly_divmod by zero")
    if len(a) < len(b):
        return [], a
    inv_lc = pow(b[-1], -1, p)
    q = [0] * (len(a) - len(b) + 1)
    r = list(a)
    db = len(b) - 1
    while len(r) >= len(b):
        deg_diff = len(r) - len(b)
        coef = (r[-1] * inv_lc) % p
        q[deg_diff] = coef
        for i in range(db + 1):
            r[deg_diff + i] = (r[deg_diff + i] - coef * b[i]) % p
        while r and r[-1] == 0:
            r.pop()
    return poly_trim(q, p), r


def poly_mod(a, m, p):
    _, r = poly_divmod(a, m, p)
    return r


def poly_monic(a, p):
    a = poly_trim(a, p)
    if not a:
        return []
    inv_lc = pow(a[-1], -1, p)
    return [(c * inv_lc) % p for c in a]


def poly_gcd(a, b, p):
    a = poly_trim(a, p)
    b = poly_trim(b, p)
    while b:
        _, r = poly_divmod(a, b, p)
        a, b = b, r
    return poly_monic(a, p)


def poly_powmod(base, exp, mod, p):
    res = [1]
    cur = poly_mod(base, mod, p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mod(poly_mul(res, cur, p), mod, p)
        cur = poly_mod(poly_mul(cur, cur, p), mod, p)
        e >>= 1
    return res


def poly_eval(f, x, p):
    acc = 0
    for c in reversed(f):
        acc = (acc * x + c) % p
    return acc


def cantor_zassenhaus_roots(f, p, seed_bytes):
    """
    Find all distinct roots of f(x) in F_p via h = gcd(f(x), x^p - x)
    followed by deterministic Cantor-Zassenhaus equal-degree splitting.
    """
    f = poly_monic(f, p)
    if len(f) <= 1:
        return []
    # Compute x^p - x mod f
    xp = poly_powmod([0, 1], p, f, p)
    xpmx = poly_sub(xp, [0, 1], p)
    h = poly_gcd(f, xpmx, p)

    roots = []
    stack = [h]
    ctr = 0
    half_pm1 = (p - 1) // 2

    while stack:
        cur = stack.pop()
        deg = len(cur) - 1
        if deg <= 0:
            continue
        if deg == 1:
            # cur = c0 + x => root = -c0 mod p
            roots.append((-cur[0]) % p)
            continue
        # Deterministic shift c in F_p
        split = None
        while split is None:
            digest = hashlib.sha256(seed_bytes + ctr.to_bytes(8, "big")).digest()
            ctr += 1
            c = int.from_bytes(digest[:8], "big") % p
            # Test if -c is already a root
            if poly_eval(cur, (-c) % p, p) == 0:
                split = [c, 1]
                break
            g1 = poly_powmod([c, 1], half_pm1, cur, p)
            g2 = poly_sub(g1, [1], p)
            d = poly_gcd(cur, g2, p)
            if 1 <= len(d) - 1 < deg:
                split = d
                break
        q, _ = poly_divmod(cur, split, p)
        stack.append(poly_monic(split, p))
        stack.append(poly_monic(q, p))

    return sorted(set(roots))


def division_polys_1_to_7(a, b, p):
    """
    Exact reduced division polynomials f_1..f_7 in F_p[x] for y^2 = x^3 + a*x + b:
      - psi_m = f_m for odd m
      - psi_m = 2*y * f_m for even m
    Uses the standard recurrence with g(x) = x^3 + a*x + b and (2y)^4 = 16*g(x)^2.
    """
    g = poly_trim([b % p, a % p, 0, 1], p)
    g2_16 = poly_scale(poly_mul(g, g, p), 16, p)

    f = [None] * 8
    f[0] = []
    f[1] = [1]
    f[2] = [1]
    f[3] = poly_trim([(-a * a) % p, (12 * b) % p, (6 * a) % p, 0, 3 % p], p)
    f[4] = poly_scale(
        poly_trim(
            [
                (-8 * b * b - a * a * a) % p,
                (-4 * a * b) % p,
                (-5 * a * a) % p,
                (20 * b) % p,
                (5 * a) % p,
                0,
                1,
            ],
            p,
        ),
        2,
        p,
    )

    # Recurrence for m = 5, 6, 7:
    # m = 2n + 1:
    #   n even => f_{2n+1} = 16*g^2 * f_{n+2} * f_n^3 - f_{n-1} * f_{n+1}^3
    #   n odd  => f_{2n+1} = f_{n+2} * f_n^3 - 16*g^2 * f_{n-1} * f_{n+1}^3
    # m = 2n:
    #   f_{2n} = f_n * (f_{n+2} * f_{n-1}^2 - f_{n-2} * f_{n+1}^2)
    def poly_cube(u):
        return poly_mul(poly_mul(u, u, p), u, p)

    def poly_sq(u):
        return poly_mul(u, u, p)

    for m in (5, 6, 7):
        if m % 2 == 1:
            n = m // 2
            t1 = poly_mul(f[n + 2], poly_cube(f[n]), p)
            t2 = poly_mul(f[n - 1], poly_cube(f[n + 1]), p)
            if n % 2 == 0:
                f[m] = poly_sub(poly_mul(g2_16, t1, p), t2, p)
            else:
                f[m] = poly_sub(t1, poly_mul(g2_16, t2, p), p)
        else:
            n = m // 2
            t1 = poly_mul(f[n + 2], poly_sq(f[n - 1]), p)
            t2 = poly_mul(f[n - 2], poly_sq(f[n + 1]), p)
            f[m] = poly_mul(f[n], poly_sub(t1, t2, p), p)

    return g, f


# -------- Elliptic curve arithmetic --------

def ec_add(p1, p2, a, p):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, pt, a, p):
    if k == 0 or pt is None:
        return None
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return res


def enumerate_points(a, b, p):
    pts = [None]
    for x in range(p):
        y = sqrt_mod((x * x * x + a * x + b) % p, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (-y) % p))
    return pts


def main():
    violations = 0
    n_curves = len(CURVES)

    ordinary_ok_count = 0
    degree_checks_ok = 0
    degree_checks_total = 0

    lifted_points_total = 0
    lifted_points_ok = 0
    odd_cells_total = 0
    odd_torsion_match_ok = 0
    odd_allowed_size_ok = 0
    odd_div_equiv_ok = 0

    m2_match_ok = 0
    m4_match_ok = 0

    # Track torsion regime counts for m in {3, 5, 7}
    regime = {3: {1: 0, 3: 0, 9: 0}, 5: {1: 0, 5: 0, 25: 0}, 7: {1: 0, 7: 0, 49: 0}}
    lifted_by_m = {3: 0, 5: 0, 7: 0}
    div_true_by_m = {3: 0, 5: 0, 7: 0}

    for idx, (p, a, b) in enumerate(CURVES):
        disc = (4 * pow(a, 3, p) + 27 * b * b) % p
        if not (is_prime(p) and disc != 0):
            violations += 1
            continue

        pts = enumerate_points(a, b, p)
        N = len(pts)
        trace = p + 1 - N
        if trace % p != 0:
            ordinary_ok_count += 1
        else:
            violations += 1

        g, f = division_polys_1_to_7(a, b, p)

        # Verify exact reduced division polynomial degrees: f_3:4, f_4:6, f_5:12, f_6:16, f_7:24
        for m, exp_deg in ((3, 4), (4, 6), (5, 12), (6, 16), (7, 24)):
            degree_checks_total += 1
            if len(f[m]) - 1 == exp_deg:
                degree_checks_ok += 1
            else:
                violations += 1

        # m = 2: roots of g(x) = x^3 + a*x + b
        roots_2 = cantor_zassenhaus_roots(g, p, f"T8505-c{idx}-m2".encode())
        e2_direct = sum(1 for P in pts if ec_mul_unreduced(2, P, a, p) is None)
        e2_from_poly = 1 + len(roots_2)
        for rx in roots_2:
            if ec_mul_unreduced(2, (rx, 0), a, p) is not None:
                violations += 1
        if e2_from_poly == e2_direct and e2_from_poly in (1, 2, 4):
            m2_match_ok += 1
        else:
            violations += 1

        # m = 4: E[2] + lifted nonzero-QR roots of f_4(x)
        roots_4 = cantor_zassenhaus_roots(f[4], p, f"T8505-c{idx}-m4".encode())
        r4 = 0
        for rx in roots_4:
            rhs = (rx * rx * rx + a * rx + b) % p
            if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                ry = sqrt_mod(rhs, p)
                r4 += 1
                if ec_mul_unreduced(4, (rx, ry), a, p) is not None:
                    violations += 1
                if ec_mul_unreduced(4, (rx, (-ry) % p), a, p) is not None:
                    violations += 1
        e4_direct = sum(1 for P in pts if ec_mul_unreduced(4, P, a, p) is None)
        e4_from_poly = e2_from_poly + 2 * r4
        if e4_from_poly == e4_direct and e4_from_poly in (1, 2, 4, 8, 16):
            m4_match_ok += 1
        else:
            violations += 1

        # Odd primes m in {3, 5, 7}
        for m in ODD_PRIMES:
            odd_cells_total += 1
            roots_m = cantor_zassenhaus_roots(f[m], p, f"T8505-c{idx}-m{m}".encode())
            r_m = 0
            for rx in roots_m:
                # Confirm rx is truly a root of psi_m(x)
                if poly_eval(f[m], rx, p) != 0:
                    violations += 1
                rhs = (rx * rx * rx + a * rx + b) % p
                if rhs != 0 and pow(rhs, (p - 1) // 2, p) == 1:
                    ry = sqrt_mod(rhs, p)
                    r_m += 1
                    for pt in ((rx, ry), (rx, (-ry) % p)):
                        lifted_points_total += 1
                        lifted_by_m[m] += 1
                        if ec_mul_unreduced(m, pt, a, p) is None:
                            lifted_points_ok += 1
                        else:
                            violations += 1

            em_from_poly = 1 + 2 * r_m
            em_direct = sum(1 for P in pts if ec_mul_unreduced(m, P, a, p) is None)
            allowed = (1, m, m * m)

            if em_from_poly == em_direct:
                odd_torsion_match_ok += 1
            else:
                violations += 1

            if em_from_poly in allowed:
                odd_allowed_size_ok += 1
                regime[m][em_from_poly] += 1
            else:
                violations += 1

            div_lhs = (N % m == 0)
            div_rhs = (r_m >= (m - 1) // 2)
            if div_lhs:
                div_true_by_m[m] += 1
            if div_lhs == div_rhs:
                odd_div_equiv_ok += 1
            else:
                violations += 1

    out = {
        "task": "T-8505",
        "n_curves": n_curves,
        "primes": "1009,2029,4099",
        "ordinary_ok_count": ordinary_ok_count,
        "degree_checks_total": degree_checks_total,
        "degree_checks_ok": degree_checks_ok,
        "m2_match_ok": m2_match_ok,
        "m4_match_ok": m4_match_ok,
        "odd_cells_total": odd_cells_total,
        "odd_torsion_match_ok": odd_torsion_match_ok,
        "odd_allowed_size_ok": odd_allowed_size_ok,
        "odd_div_equiv_ok": odd_div_equiv_ok,
        "lifted_points_total": lifted_points_total,
        "lifted_points_ok": lifted_points_ok,
        "m3_lifted_points": lifted_by_m[3],
        "m5_lifted_points": lifted_by_m[5],
        "m7_lifted_points": lifted_by_m[7],
        "m3_div_curves": div_true_by_m[3],
        "m5_div_curves": div_true_by_m[5],
        "m7_div_curves": div_true_by_m[7],
        "m3_regime_1": regime[3][1],
        "m3_regime_3": regime[3][3],
        "m3_regime_9": regime[3][9],
        "m5_regime_1": regime[5][1],
        "m5_regime_5": regime[5][5],
        "m5_regime_25": regime[5][25],
        "m7_regime_1": regime[7][1],
        "m7_regime_7": regime[7][7],
        "m7_regime_49": regime[7][49],
        "violations": violations,
        "hypothesis_supported": (
            violations == 0
            and ordinary_ok_count == n_curves
            and odd_torsion_match_ok == odd_cells_total
            and odd_allowed_size_ok == odd_cells_total
            and odd_div_equiv_ok == odd_cells_total
            and lifted_points_ok == lifted_points_total
            and m2_match_ok == n_curves
            and m4_match_ok == n_curves
        ),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

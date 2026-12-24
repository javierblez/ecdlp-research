#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7845:
Tate normal form E(b, c): y^2 + (1 - c)*x*y - b*y = x^3 - b*x^2
and universal torsion families X_1(4), X_1(5), X_1(6), X_1(7).

Checks exact affine coordinates of P=(0,0), -P, 2P, -(2P), 3P, -(3P), -(4P),
exact factored discriminants, and exact point orders 4, 5, 6, 7 over prime
fields F_p (p in {101, 127, 251, 503, 1009}).

Emits flat, timing-free ECDLP_RESULT_JSON. Makes no ECDLP complexity or
security claims.
"""

import json
import time

PRIMES = (101, 127, 251, 503, 1009)


def tate_disc(b: int, c: int, p: int) -> int:
    """Exact Weierstrass discriminant of E(b, c) mod p."""
    a1 = (1 - c) % p
    a2 = (-b) % p
    a3 = (-b) % p
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (a1 * a3) % p
    b6 = (a3 * a3) % p
    b8 = (a2 * a3 * a3) % p
    return (-b2 * b2 * b8 - 8 * pow(b4, 3, p) - 27 * b6 * b6 + 9 * b2 * b4 * b6) % p


def on_tate(pt, b: int, c: int, p: int) -> bool:
    if pt is None:
        return True
    x, y = pt
    lhs = (y * y + (1 - c) * x * y - b * y) % p
    rhs = (x * x * x - b * x * x) % p
    return lhs == rhs


def tate_neg(pt, b: int, c: int, p: int):
    if pt is None:
        return None
    x, y = pt
    return (x, (-y - (1 - c) * x + b) % p)


def tate_add(p1, p2, b: int, c: int, p: int):
    """Exact general Weierstrass addition on E(b, c) over F_p."""
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    a1 = (1 - c) % p
    a2 = (-b) % p
    a3 = (-b) % p
    if x1 == x2:
        if (y1 + y2 + a1 * x1 + a3) % p == 0:
            return None
        num = (3 * x1 * x1 + 2 * a2 * x1 - a1 * y1) % p
        den = (2 * y1 + a1 * x1 + a3) % p
        lam = (num * pow(den, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam + a1 * lam - a2 - x1 - x2) % p
    y3 = (-(lam * (x3 - x1) + y1) - a1 * x3 - a3) % p
    return (x3, y3)


def tate_mul(k: int, pt, b: int, c: int, p: int):
    if k < 0:
        return tate_mul(-k, tate_neg(pt, b, c, p), b, c, p)
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = tate_add(res, cur, b, c, p)
        cur = tate_add(cur, cur, b, c, p)
        k >>= 1
    return res


def exact_order_check(pt, target_order: int, b: int, c: int, p: int) -> bool:
    """Return True iff pt has exact order `target_order` (k*pt != O for 1 <= k < n, n*pt == O)."""
    cur = None
    for k in range(1, target_order):
        cur = tate_add(cur, pt, b, c, p)
        if cur is None or not on_tate(cur, b, c, p):
            return False
    cur = tate_add(cur, pt, b, c, p)
    return cur is None


def check_coordinate_identities(b: int, c: int, p: int) -> bool:
    """Verify exact affine formulas for P, -P, 2P, -(2P), 3P, -(3P), and (if c!=0) -(4P)."""
    P = (0, 0)
    if not on_tate(P, b, c, p):
        return False
    if tate_neg(P, b, c, p) != (0, b % p):
        return False
    P2 = tate_mul(2, P, b, c, p)
    if P2 != (b % p, (b * c) % p):
        return False
    if tate_neg(P2, b, c, p) != (b % p, 0):
        return False
    P3 = tate_mul(3, P, b, c, p)
    if P3 != (c % p, (b - c) % p):
        return False
    if tate_neg(P3, b, c, p) != (c % p, (c * c) % p):
        return False
    if c % p != 0:
        P4 = tate_mul(4, P, b, c, p)
        inv_c2 = pow((c * c) % p, -1, p)
        inv_c3 = pow((c * c * c) % p, -1, p)
        exp_x = (b * (b - c) % p) * inv_c2 % p
        exp_y = (b * (b - c) % p) * ((b - c) % p) % p * inv_c3 % p
        if tate_neg(P4, b, c, p) != (exp_x, exp_y):
            return False
    return True


def main():
    t0 = time.monotonic()
    violations = 0

    coord_checks = 0
    x1_4_curves = 0
    x1_4_exact_order4 = 0
    x1_5_curves = 0
    x1_5_exact_order5 = 0
    x1_6_curves = 0
    x1_6_exact_order6 = 0
    x1_7_curves = 0
    x1_7_exact_order7 = 0
    disc_formula_checks = 0
    disc_formula_matches = 0

    P = (0, 0)

    for p in PRIMES:
        # 1. General (b, c) coordinate identity spot sweep (50 smooth pairs per prime)
        tested_gen = 0
        for b in range(1, p):
            c = (7 * b + 3) % p
            if tate_disc(b, c, p) == 0:
                continue
            if check_coordinate_identities(b, c, p):
                coord_checks += 1
            else:
                violations += 1
            tested_gen += 1
            if tested_gen >= 50:
                break

        # 2. X_1(4): c = 0, Delta = b^4 * (1 + 16*b)
        for b in range(1, p):
            disc = tate_disc(b, 0, p)
            formula = (pow(b, 4, p) * (1 + 16 * b)) % p
            disc_formula_checks += 1
            if disc == formula:
                disc_formula_matches += 1
            else:
                violations += 1
            if disc == 0:
                continue
            x1_4_curves += 1
            if check_coordinate_identities(b, 0, p) and exact_order_check(P, 4, b, 0, p):
                x1_4_exact_order4 += 1
            else:
                violations += 1

        # 3. X_1(5): b = c, Delta = b^5 * (b^2 - 11*b - 1)
        for b in range(1, p):
            disc = tate_disc(b, b, p)
            formula = (pow(b, 5, p) * (b * b - 11 * b - 1)) % p
            disc_formula_checks += 1
            if disc == formula:
                disc_formula_matches += 1
            else:
                violations += 1
            if disc == 0:
                continue
            x1_5_curves += 1
            if check_coordinate_identities(b, b, p) and exact_order_check(P, 5, b, b, p):
                x1_5_exact_order5 += 1
            else:
                violations += 1

        # 4. X_1(6): b = c + c^2, Delta = c^6 * (c + 1)^3 * (9*c + 1)
        for c in range(1, p):
            b = (c + c * c) % p
            disc = tate_disc(b, c, p)
            formula = (pow(c, 6, p) * pow(c + 1, 3, p) % p * (9 * c + 1)) % p
            disc_formula_checks += 1
            if disc == formula:
                disc_formula_matches += 1
            else:
                violations += 1
            if disc == 0:
                continue
            x1_6_curves += 1
            if check_coordinate_identities(b, c, p) and exact_order_check(P, 6, b, c, p):
                x1_6_exact_order6 += 1
            else:
                violations += 1

        # 5. X_1(7): b = d^3 - d^2, c = d^2 - d, Delta = d^7*(d-1)^7*(d^3 - 8*d^2 + 5*d + 1)
        for d in range(2, p):
            b = (d * d * d - d * d) % p
            c = (d * d - d) % p
            if (b * (b - c) - pow(c, 3, p)) % p != 0:
                violations += 1
            disc = tate_disc(b, c, p)
            formula = (pow(d, 7, p) * pow(d - 1, 7, p) % p * (d * d * d - 8 * d * d + 5 * d + 1)) % p
            disc_formula_checks += 1
            if disc == formula:
                disc_formula_matches += 1
            else:
                violations += 1
            if disc == 0:
                continue
            x1_7_curves += 1
            if check_coordinate_identities(b, c, p) and exact_order_check(P, 7, b, c, p):
                x1_7_exact_order7 += 1
            else:
                violations += 1

    elapsed = time.monotonic() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-7845 Tate normal form over primes {PRIMES}: "
        f"gen_coords={coord_checks}, disc={disc_formula_matches}/{disc_formula_checks}, "
        f"X1(4)={x1_4_exact_order4}/{x1_4_curves}, X1(5)={x1_5_exact_order5}/{x1_5_curves}, "
        f"X1(6)={x1_6_exact_order6}/{x1_6_curves}, X1(7)={x1_7_exact_order7}/{x1_7_curves}, "
        f"violations={violations}"
    )

    out = {
        "task": "T-7845",
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(PRIMES),
        "primes_list": ",".join(str(p) for p in PRIMES),
        "general_coordinate_checks": coord_checks,
        "discriminant_formula_checks": disc_formula_checks,
        "discriminant_formula_matches": disc_formula_matches,
        "x1_4_smooth_curves": x1_4_curves,
        "x1_4_exact_order4_verified": x1_4_exact_order4,
        "x1_5_smooth_curves": x1_5_curves,
        "x1_5_exact_order5_verified": x1_5_exact_order5,
        "x1_6_smooth_curves": x1_6_curves,
        "x1_6_exact_order6_verified": x1_6_exact_order6,
        "x1_7_smooth_curves": x1_7_curves,
        "x1_7_exact_order7_verified": x1_7_exact_order7,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

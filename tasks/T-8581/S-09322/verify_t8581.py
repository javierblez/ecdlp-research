#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-8581 (ECDLP.R375.H1):
Verifies across 5 nonsingular short Weierstrass curves over p in {1009, 2029, 4099}:
  1. Algebraic identities f'^2 - 8*x*f = phi2 and phi2^3 + a*phi2*(4f)^2 + b*(4f)^3 = omega2^2
     at every x in F_p.
  2. Exact doubling maps x(2P) = phi2(x)/(4*f(x)) and y(2P) = omega2(x)/(8*y^3)
     exhaustively across EVERY non-2-torsion affine point P in E_{a,b}(F_p)
     (>10,000 points total, far exceeding >=200).
  3. Exact order-4 bijection: every root x of omega2(x) in F_p that lifts to
     P = (x, +-y) on E_{a,b}(F_p) has exact order 4 (2P != O, y(2P) = 0, 4P = O),
     and conversely every exact order-4 point of E_{a,b}(F_p) is a lifted root
     of omega2(x).

Pure Python stdlib only; deterministic; flat timing-free ECDLP_RESULT_JSON.
"""

import json
import sys
import time


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def f_poly(a, b, x, p):
    return (x * x * x + a * x + b) % p


def f_deriv(a, x, p):
    return (3 * x * x + a) % p


def phi2(a, b, x, p):
    x2 = (x * x) % p
    return (x2 * x2 - 2 * a * x2 - 8 * b * x + a * a) % p


def omega2(a, b, x, p):
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    x4 = (x2 * x2) % p
    x6 = (x3 * x3) % p
    return (
        x6
        + 5 * a * x4
        + 20 * b * x3
        - 5 * a * a * x2
        - 4 * a * b * x
        - 8 * b * b
        - a * a * a
    ) % p


def aff_dbl(P, a, p):
    if P is None:
        return None
    x, y = P
    if y == 0:
        return None
    lam = ((3 * x * x + a) * pow(2 * y, -1, p)) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * (x - x2) - y) % p
    return (x2, y2)


def enumerate_curve(a, b, p):
    sq_map = {}
    for y in range(p):
        sq_map.setdefault((y * y) % p, []).append(y)
    pts = [None]
    for x in range(p):
        rhs = f_poly(a, b, x, p)
        if rhs in sq_map:
            for y in sq_map[rhs]:
                pts.append((x, y))
    return pts, sq_map


def verify_curve(p, a, b):
    assert is_prime(p) and p > 3
    disc = (4 * pow(a, 3, p) + 27 * b * b) % p
    assert disc != 0, f"Singular curve ({p}, {a}, {b})"

    pts, sq_map = enumerate_curve(a, b, p)

    # 1. Verify both algebraic identities at every x in F_p
    id1_ok = 0
    id2_ok = 0
    omega_roots = []
    for x in range(p):
        fv = f_poly(a, b, x, p)
        fp = f_deriv(a, x, p)
        ph = phi2(a, b, x, p)
        om = omega2(a, b, x, p)
        if (fp * fp - 8 * x * fv) % p == ph:
            id1_ok += 1
        f4 = (4 * fv) % p
        lhs2 = (pow(ph, 3, p) + a * ph * f4 * f4 + b * pow(f4, 3, p)) % p
        if lhs2 == (om * om) % p:
            id2_ok += 1
        if om == 0:
            omega_roots.append(x)

    # 2. Exhaustively verify x(2P)=phi2/(4f), y(2P)=omega2/(8y^3), and find all order-4 points
    non2_checked = 0
    x2_matches = 0
    y2_matches = 0
    all_order4_pts = set()

    for P in pts:
        if P is None or P[1] == 0:
            continue
        x, y = P
        non2_checked += 1
        P2 = aff_dbl(P, a, p)
        assert P2 is not None
        fv = f_poly(a, b, x, p)
        ph = phi2(a, b, x, p)
        om = omega2(a, b, x, p)

        x2_formula = (ph * pow(4 * fv, -1, p)) % p
        y2_formula = (om * pow(8 * pow(y, 3, p), -1, p)) % p
        if P2[0] == x2_formula:
            x2_matches += 1
        if P2[1] == y2_formula:
            y2_matches += 1

        P4 = aff_dbl(P2, a, p)
        if P4 is None:
            # P != O, 2P != O, 4P = O => exact order 4
            all_order4_pts.add(P)

    # 3. Verify every lifted root of omega2(x) has exact order 4, and bijection holds
    lifted_roots = 0
    unlifted_roots = 0
    lifted_pts = set()
    lifted_order4_ok = 0

    for x in omega_roots:
        rhs = f_poly(a, b, x, p)
        if rhs == 0 or rhs not in sq_map:
            unlifted_roots += 1
            continue
        lifted_roots += 1
        for y in sq_map[rhs]:
            P = (x, y)
            lifted_pts.add(P)
            P2 = aff_dbl(P, a, p)
            P4 = aff_dbl(P2, a, p)
            if P2 is not None and P2[1] == 0 and P4 is None:
                lifted_order4_ok += 1

    bijection_ok = (lifted_pts == all_order4_pts) and (lifted_order4_ok == len(lifted_pts))

    return {
        "p": p,
        "a": a,
        "b": b,
        "order_E": len(pts),
        "id1_ok": id1_ok,
        "id2_ok": id2_ok,
        "non2_checked": non2_checked,
        "x2_matches": x2_matches,
        "y2_matches": y2_matches,
        "omega_roots": len(omega_roots),
        "lifted_roots": lifted_roots,
        "unlifted_roots": unlifted_roots,
        "lifted_pts": len(lifted_pts),
        "lifted_order4_ok": lifted_order4_ok,
        "bijection_ok": bijection_ok,
    }


def main():
    t0 = time.perf_counter()

    curves = [
        (1009, 1, 0),   # j = 1728, full E[4](F_p)
        (1009, 2, 3),   # generic, partial lifted + unlifted root
        (2029, 0, 7),   # j = 0, full E[4](F_p)
        (2029, 2, 3),   # generic
        (4099, 5, 2),   # generic, p = 3 mod 4
    ]

    results = [verify_curve(p, a, b) for p, a, b in curves]
    elapsed = time.perf_counter() - t0

    total_fp_x = sum(r["p"] for r in results)
    total_id1_ok = sum(r["id1_ok"] for r in results)
    total_id2_ok = sum(r["id2_ok"] for r in results)
    total_non2 = sum(r["non2_checked"] for r in results)
    total_x2_ok = sum(r["x2_matches"] for r in results)
    total_y2_ok = sum(r["y2_matches"] for r in results)
    total_omega_roots = sum(r["omega_roots"] for r in results)
    total_lifted_roots = sum(r["lifted_roots"] for r in results)
    total_unlifted_roots = sum(r["unlifted_roots"] for r in results)
    total_lifted_pts = sum(r["lifted_pts"] for r in results)
    total_lifted_order4_ok = sum(r["lifted_order4_ok"] for r in results)
    all_bijections_ok = all(r["bijection_ok"] for r in results)

    all_ok = (
        total_id1_ok == total_fp_x
        and total_id2_ok == total_fp_x
        and total_non2 >= 200
        and total_x2_ok == total_non2
        and total_y2_ok == total_non2
        and total_lifted_pts > 0
        and total_lifted_order4_ok == total_lifted_pts
        and all_bijections_ok
    )

    out = {
        "task": "T-8581",
        "theorem": "ECDLP.R375.H1",
        "curves_tested": len(curves),
        "total_fp_x_checked": total_fp_x,
        "total_id1_passed": total_id1_ok,
        "total_id2_passed": total_id2_ok,
        "total_non2_points_checked": total_non2,
        "total_x2_formula_passed": total_x2_ok,
        "total_y2_formula_passed": total_y2_ok,
        "total_omega2_roots_found": total_omega_roots,
        "total_lifted_omega2_roots": total_lifted_roots,
        "total_unlifted_omega2_roots": total_unlifted_roots,
        "total_lifted_order4_points": total_lifted_pts,
        "total_lifted_order4_verified": total_lifted_order4_ok,
        "all_order4_bijections_ok": all_bijections_ok,
        "all_checks_passed": all_ok,
    }
    for idx, r in enumerate(results, 1):
        out[f"c{idx}_p"] = r["p"]
        out[f"c{idx}_order_E"] = r["order_E"]
        out[f"c{idx}_non2_checked"] = r["non2_checked"]
        out[f"c{idx}_lifted_order4_pts"] = r["lifted_pts"]
        out[f"c{idx}_bijection_ok"] = r["bijection_ok"]

    print(f"Completed T-8581 verification in {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()

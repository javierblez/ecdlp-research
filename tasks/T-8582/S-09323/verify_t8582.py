#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-8582 (ECDLP.R375.H2):
Verifies across 6 nonsingular short Weierstrass curves over p in {1009, 2029, 4099}:
  1. Both polynomial identities phi2(x) - 4*x*f(x) = -psi3(x) and
     f'(x)*psi3(x) - 8*f(x)^2 = omega2(x) at every x in F_p.
  2. Exact doubling y-coordinate formula y(2P) = omega2(x) / (8*y^3) and
     x(2P) - x = -psi3(x) / (4*f(x)) exhaustively across EVERY non-2-torsion
     affine point P in E_{a,b}(F_p).
  3. Exact 1-to-1 bijection between rational 3-torsion points E[3](F_p)\\{O}
     (verified by unreduced affine addition 3P = (2P) + P = O with P != O) and
     points (x, +-y) lifted from roots of psi3(x) with f(x) a nonzero square mod p.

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


def psi3(a, b, x, p):
    x2 = (x * x) % p
    return (3 * x2 * x2 + 6 * a * x2 + 12 * b * x - a * a) % p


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


def aff_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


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
    assert disc != 0

    pts, sq_map = enumerate_curve(a, b, p)

    # 1. Exhaustive polynomial identities over all x in F_p
    id1_ok = 0
    id2_ok = 0
    psi3_roots = []
    for x in range(p):
        fv = f_poly(a, b, x, p)
        fp = f_deriv(a, x, p)
        ph = phi2(a, b, x, p)
        ps = psi3(a, b, x, p)
        om = omega2(a, b, x, p)
        if (ph - 4 * x * fv) % p == (-ps) % p:
            id1_ok += 1
        if (fp * ps - 8 * fv * fv) % p == om:
            id2_ok += 1
        if ps == 0:
            psi3_roots.append(x)

    # 2. Exhaustive non-2-torsion doubling checks + direct 3-torsion enumeration
    non2_checked = 0
    dx2_matches = 0
    y2_matches = 0
    direct_order3_pts = set()

    for P in pts:
        if P is None or P[1] == 0:
            continue
        x, y = P
        non2_checked += 1
        P2 = aff_add(P, P, a, p)
        assert P2 is not None
        fv = f_poly(a, b, x, p)
        ps = psi3(a, b, x, p)
        om = omega2(a, b, x, p)

        dx2_formula = ((-ps) * pow(4 * fv, -1, p)) % p
        y2_formula = (om * pow(8 * pow(y, 3, p), -1, p)) % p
        if (P2[0] - x) % p == dx2_formula:
            dx2_matches += 1
        if P2[1] == y2_formula:
            y2_matches += 1

        P3 = aff_add(P2, P, a, p)
        if P3 is None:
            direct_order3_pts.add(P)

    # 3. Roots of psi3(x) lifting to E(F_p)
    lifted_roots = 0
    unlifted_roots = 0
    lifted_pts = set()
    lifted_order3_ok = 0

    for x in psi3_roots:
        rhs = f_poly(a, b, x, p)
        if rhs == 0 or rhs not in sq_map:
            unlifted_roots += 1
            continue
        lifted_roots += 1
        for y in sq_map[rhs]:
            P = (x, y)
            lifted_pts.add(P)
            P2 = aff_add(P, P, a, p)
            P3 = aff_add(P2, P, a, p)
            if P2 == (x, (-y) % p) and P3 is None:
                lifted_order3_ok += 1

    bijection_ok = (lifted_pts == direct_order3_pts) and (lifted_order3_ok == len(lifted_pts))

    return {
        "p": p,
        "a": a,
        "b": b,
        "order_E": len(pts),
        "id1_ok": id1_ok,
        "id2_ok": id2_ok,
        "non2_checked": non2_checked,
        "dx2_matches": dx2_matches,
        "y2_matches": y2_matches,
        "psi3_roots": len(psi3_roots),
        "lifted_roots": lifted_roots,
        "unlifted_roots": unlifted_roots,
        "order3_pts": len(lifted_pts),
        "lifted_order3_ok": lifted_order3_ok,
        "bijection_ok": bijection_ok,
    }


def main():
    t0 = time.perf_counter()

    curves = [
        (1009, 0, 7),   # j = 0, cyclic E[3] = C_3
        (1009, 2, 3),   # generic, cyclic E[3] = C_3
        (2029, 4, 5),   # generic, FULL E[3](F_2029) = C_3 x C_3 (8 order-3 pts)
        (2029, 0, 1),   # j = 0, cyclic E[3] = C_3
        (4099, 0, 1),   # j = 0, p = 3 mod 4
        (4099, 5, 2),   # generic, p = 3 mod 4
    ]

    results = [verify_curve(p, a, b) for p, a, b in curves]
    elapsed = time.perf_counter() - t0

    total_fp_x = sum(r["p"] for r in results)
    total_id1_ok = sum(r["id1_ok"] for r in results)
    total_id2_ok = sum(r["id2_ok"] for r in results)
    total_non2 = sum(r["non2_checked"] for r in results)
    total_dx2_ok = sum(r["dx2_matches"] for r in results)
    total_y2_ok = sum(r["y2_matches"] for r in results)
    total_psi3_roots = sum(r["psi3_roots"] for r in results)
    total_lifted_roots = sum(r["lifted_roots"] for r in results)
    total_order3_pts = sum(r["order3_pts"] for r in results)
    total_order3_ok = sum(r["lifted_order3_ok"] for r in results)
    all_bijections_ok = all(r["bijection_ok"] for r in results)

    all_ok = (
        total_id1_ok == total_fp_x
        and total_id2_ok == total_fp_x
        and total_dx2_ok == total_non2
        and total_y2_ok == total_non2
        and total_order3_pts > 0
        and total_order3_ok == total_order3_pts
        and all_bijections_ok
    )

    out = {
        "task": "T-8582",
        "theorem": "ECDLP.R375.H2",
        "curves_tested": len(curves),
        "total_fp_x_checked": total_fp_x,
        "total_id1_passed": total_id1_ok,
        "total_id2_passed": total_id2_ok,
        "total_non2_points_checked": total_non2,
        "total_dx2_formula_passed": total_dx2_ok,
        "total_y2_formula_passed": total_y2_ok,
        "total_psi3_roots_found": total_psi3_roots,
        "total_lifted_psi3_roots": total_lifted_roots,
        "total_order3_points": total_order3_pts,
        "total_order3_verified": total_order3_ok,
        "all_order3_bijections_ok": all_bijections_ok,
        "all_checks_passed": all_ok,
    }
    for idx, r in enumerate(results, 1):
        out[f"c{idx}_p"] = r["p"]
        out[f"c{idx}_order_E"] = r["order_E"]
        out[f"c{idx}_non2_checked"] = r["non2_checked"]
        out[f"c{idx}_order3_pts"] = r["order3_pts"]
        out[f"c{idx}_bijection_ok"] = r["bijection_ok"]

    print(f"Completed T-8582 verification in {elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()

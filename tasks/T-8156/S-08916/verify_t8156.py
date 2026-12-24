#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8156 (ECDLP.R387J0.H1):
5th division polynomial psi_5(x) = Q_5(b, x^3) on j = 0 curves.

Over the j = 0 prime curve E: y^2 = x^3 + 16 over F_p, p = 211 (prime), with
exact curve order #E = 225 = 9 * 25 (full rational 5-torsion):
  1. counts all points on E(F_211), certifies #E = 225 and 25 | #E;
  2. enumerates all 25 rational 5-torsion points (24 nonzero), verifies every
     nontrivial 5-torsion point has x-coordinate x satisfying
     psi_5(x) = 5*x^12 + 380*b*x^9 - 240*b^2*x^6 - 1600*b^3*x^3 - 256*b^4 = 0;
  3. scans all x in F_211 for roots of psi_5, confirming exactly 12 roots that
     equal the 12 distinct x-coordinates of the 24 nontrivial 5-torsion points;
  4. checks the H1 identity psi_4*psi_2^3 - psi_3^3 = Q_5(b,x^3) on 50
     deterministic points of E(F_211).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = 211
B = 16
EXPECTED_ORDER = 225
NUM_H1_CHECKS = 50


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, Pt):
    res = None
    cur = Pt
    while k > 0:
        if k & 1:
            res = ec_add(res, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return res


def psi5(x: int) -> int:
    return (
        5 * pow(x, 12, P)
        + 380 * B * pow(x, 9, P)
        - 240 * B * B * pow(x, 6, P)
        - 1600 * pow(B, 3, P) * pow(x, 3, P)
        - 256 * pow(B, 4, P)
    ) % P


def main():
    violations = 0
    p_prime = is_prime(P)
    if not p_prime:
        violations += 1

    sqrt_map = {}
    for y in range(P):
        sqrt_map.setdefault((y * y) % P, y)

    points = []
    for x in range(P):
        rhs = (x * x * x + B) % P
        if rhs in sqrt_map:
            y = sqrt_map[rhs]
            points.append((x, y))
            if y != 0:
                points.append((x, (-y) % P))
    order = len(points) + 1  # plus O
    order_ok = (order == EXPECTED_ORDER and order % 25 == 0)
    if not order_ok:
        violations += 1

    # Enumerate rational 5-torsion points (including O): [5]P = O.
    all_pts = [None] + points
    tors5 = [Pt for Pt in all_pts if ec_mul_unreduced(5, Pt) is None]
    nontrivial = [Pt for Pt in tors5 if Pt is not None]
    tors_x = sorted({Pt[0] for Pt in nontrivial})
    full_5_torsion_ok = (len(tors5) == 25 and len(nontrivial) == 24 and len(tors_x) == 12)
    if not full_5_torsion_ok:
        violations += 1

    all_torsion_roots = all(psi5(Pt[0]) == 0 for Pt in nontrivial)
    if not all_torsion_roots:
        violations += 1

    roots = sorted([x for x in range(P) if psi5(x) == 0])
    root_set_ok = (roots == tors_x and len(roots) == 12)
    if not root_set_ok:
        violations += 1

    # Verify H1 polynomial identity psi4*psi2^3 - psi3^3 = Q5 at deterministic points.
    h1_ok = 0
    ordered = sorted(points)
    for idx in range(NUM_H1_CHECKS):
        h = hashlib.sha256(f"T-8156:pt:{idx}".encode()).digest()
        x, y = ordered[int.from_bytes(h[:8], "big") % len(ordered)]
        psi2 = (2 * y) % P
        psi3 = (3 * pow(x, 4, P) + 12 * B * x) % P
        psi4 = (4 * y * (pow(x, 6, P) + 20 * B * pow(x, 3, P) - 8 * B * B)) % P
        lhs = (psi4 * pow(psi2, 3, P) - pow(psi3, 3, P)) % P
        if lhs == psi5(x):
            h1_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-8156",
        "p": P,
        "b": B,
        "p_prime": p_prime,
        "curve_order": order,
        "curve_order_eq_225": order_ok,
        "rational_5_torsion_points": len(tors5),
        "nontrivial_5_torsion_points": len(nontrivial),
        "distinct_5_torsion_x_coords": len(tors_x),
        "psi5_roots_in_Fp": len(roots),
        "all_nontrivial_5torsion_are_psi5_roots": all_torsion_roots,
        "psi5_root_set_equals_torsion_x_coords": root_set_ok,
        "h1_identity_checks_ok": h1_ok,
        "h1_identity_checks_total": NUM_H1_CHECKS,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and full_5_torsion_ok
            and all_torsion_roots
            and root_set_ok
            and h1_ok == NUM_H1_CHECKS
        ),
    }
    print("T-8156 fifth division polynomial verifier: p=211, b=16, order=225, full rational 5-torsion.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

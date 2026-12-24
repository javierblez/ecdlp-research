#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8330 (ECDLP.R366.H1):
Billet-Joye Jacobi quartic unified addition identities and edge cases.

Over the Jacobi quartic y^2 = d*x^4 + 2*a*x^2 + 1 with d = 5, a = 3 and
p = 1000003 (prime, p = 3 mod 4; d = 5 certified non-square mod p):
  1. certifies p prime, d non-square (completeness), and builds 50
     deterministic nonzero-x curve points;
  2. verifies 50/50 unified additions preserve the quartic, commutativity
     50/50, associativity 50/50, two-sided neutral-element behavior 50/50,
     negation cancellation P + (-x,y) = (0,1) 50/50, and doubling curve
     preservation 50/50;
  3. verifies edge cases O+O=O, O+P=P=P+O, P+(-P)=O.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = 1000003
D = 5
A = 3
NUM_POINTS = 50


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def sqrt_mod(v):
    v %= P
    if v == 0:
        return 0
    if pow(v, (P - 1) // 2, P) != 1:
        return None
    return pow(v, (P + 1) // 4, P)


def on_curve(pt):
    x, y = pt
    return (y * y - (D * pow(x, 4, P) + 2 * A * x * x + 1)) % P == 0


def jq_add(P1, P2):
    x1, y1 = P1
    x2, y2 = P2
    x1x2 = (x1 * x2) % P
    dterm = (D * x1x2 * x1x2) % P
    den = (1 - dterm) % P
    nx = (x1 * y2 + y1 * x2) % P
    ny = (
        (y1 * y2 + 2 * A * x1x2) * (1 + dterm)
        + 2 * D * x1x2 * (x1 * x1 + x2 * x2)
    ) % P
    inv = pow(den, -1, P)
    return ((nx * inv) % P, (ny * inv % P) * inv % P)


def neg_q(pt):
    return ((-pt[0]) % P, pt[1])


def det_point(label):
    ctr = 0
    while True:
        h = hashlib.sha256(f"{label}:{ctr}".encode("ascii")).digest()
        ctr += 1
        x = int.from_bytes(h[:8], "big") % P
        if x == 0:
            continue
        rhs = (D * pow(x, 4, P) + 2 * A * x * x + 1) % P
        y = sqrt_mod(rhs)
        if y is None or y == 0:
            continue
        if h[8] & 1:
            y = (-y) % P
        pt = (x, y)
        if on_curve(pt):
            return pt


def main():
    violations = 0
    p_prime = is_prime(P)
    d_nonsquare = (pow(D, (P - 1) // 2, P) == P - 1)
    if not (p_prime and d_nonsquare):
        violations += 1
    pts = [det_point(f"T-8330:pt:{i}") for i in range(NUM_POINTS)]
    distinct_ok = len(set(pts)) == NUM_POINTS
    oncurve_ok = sum(1 for pt in pts if on_curve(pt))
    if not (distinct_ok and oncurve_ok == NUM_POINTS):
        violations += 1

    add_curve_ok = 0
    comm_ok = 0
    assoc_ok = 0
    identity_ok = 0
    negation_ok = 0
    double_curve_ok = 0
    O = (0, 1)
    for i in range(NUM_POINTS):
        P1 = pts[i]
        P2 = pts[(i + 1) % NUM_POINTS]
        P3 = pts[(i + 2) % NUM_POINTS]
        S12 = jq_add(P1, P2)
        if on_curve(S12):
            add_curve_ok += 1
        else:
            violations += 1
        if jq_add(P2, P1) == S12:
            comm_ok += 1
        else:
            violations += 1
        if jq_add(S12, P3) == jq_add(P1, jq_add(P2, P3)):
            assoc_ok += 1
        else:
            violations += 1
        if jq_add(O, P1) == P1 and jq_add(P1, O) == P1:
            identity_ok += 1
        else:
            violations += 1
        if jq_add(P1, neg_q(P1)) == O:
            negation_ok += 1
        else:
            violations += 1
        if on_curve(jq_add(P1, P1)):
            double_curve_ok += 1
        else:
            violations += 1

    P0 = pts[0]
    edge_cases = [
        jq_add(O, O) == O,
        jq_add(O, P0) == P0 and jq_add(P0, O) == P0,
        jq_add(P0, neg_q(P0)) == O,
        jq_add(O, neg_q(O)) == O,
    ]
    edge_ok = sum(1 for v in edge_cases if v)
    if edge_ok != len(edge_cases):
        violations += 1

    out = {
        "task_id": "T-8330",
        "theorem": "ECDLP.R366.H1",
        "p": P,
        "d": D,
        "a": A,
        "p_is_prime": p_prime,
        "d_non_square": d_nonsquare,
        "points_tested": NUM_POINTS,
        "distinct_points_ok": distinct_ok,
        "points_on_curve_ok": oncurve_ok,
        "unified_additions_on_curve_ok": add_curve_ok,
        "commutativity_ok": comm_ok,
        "associativity_ok": assoc_ok,
        "identity_two_sided_ok": identity_ok,
        "negation_cancellation_ok": negation_ok,
        "doubling_on_curve_ok": double_curve_ok,
        "edge_cases_ok": edge_ok,
        "edge_cases_total": len(edge_cases),
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and add_curve_ok == NUM_POINTS
            and comm_ok == NUM_POINTS
            and assoc_ok == NUM_POINTS
            and identity_ok == NUM_POINTS
            and negation_ok == NUM_POINTS
            and double_curve_ok == NUM_POINTS
            and edge_ok == len(edge_cases)
        ),
    }
    print("T-8330 Jacobi quartic unified addition verifier: 50 points on y^2=5x^4+6x^2+1 mod 1000003.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

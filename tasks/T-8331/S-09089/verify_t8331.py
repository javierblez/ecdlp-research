#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8331 (ECDLP.R366.H2):
Jacobi quartic unified doubling exact curve preservation and scalar match.

Over the Jacobi quartic y^2 = d*x^4 + 2*a*x^2 + 1 with d=5, a=3, p=1000003:
  1. certifies p prime, d non-square, and a base point G on the curve;
  2. across 50 deterministic full-range scalars k computes P = [k]G by
     binary unified double-and-add, then verifies:
       - P lies on the curve;
       - unified self-addition P+P lies on the curve (50/50);
       - P+P equals scalar multiplication [2k]G computed independently by
         binary double-and-add (50/50);
       - numerator/denominator projective equation
         N_y^2 = d*N_x^4 + 2*a*N_x^2*D^2 + D^4 holds directly mod p (50/50).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

P = 1000003
D = 5
A = 3
NUM_TESTS = 50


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
    if pt is None:
        return True
    x, y = pt
    return (y * y - (D * pow(x, 4, P) + 2 * A * x * x + 1)) % P == 0


def jq_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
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


def jq_mul(k, pt):
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = jq_add(acc, cur)
        cur = jq_add(cur, cur)
        k >>= 1
    return acc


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


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (P - 3))


def main():
    violations = 0
    p_prime = is_prime(P)
    d_nonsquare = (pow(D, (P - 1) // 2, P) == P - 1)
    G = det_point("T-8331:base")
    g_on = on_curve(G)
    if not (p_prime and d_nonsquare and g_on):
        violations += 1

    self_on_curve_ok = 0
    scalar_match_ok = 0
    projective_curve_ok = 0
    for i in range(NUM_TESTS):
        k = det_scalar(f"T-8331:k:{i}")
        Pk = jq_mul(k, G)
        P2k = jq_mul(2 * k, G)
        if Pk is None or not on_curve(Pk):
            violations += 1
            continue
        x, y = Pk
        # Direct self-addition via the unified formula.
        x1x2 = (x * x) % P
        u = (x1x2 * x1x2) % P  # x^4
        dterm = (D * u) % P
        den = (1 - dterm) % P
        nx = (2 * x * y) % P
        ny = ((y * y + 2 * A * x * x) * (1 + dterm) + 4 * D * u) % P
        inv = pow(den, -1, P)
        Sself = ((nx * inv) % P, (ny * inv % P) * inv % P)
        if on_curve(Sself):
            self_on_curve_ok += 1
        else:
            violations += 1
        if Sself == jq_add(Pk, Pk) and Sself == P2k and P2k is not None:
            scalar_match_ok += 1
        else:
            violations += 1
        if (
            ny * ny
            - (D * pow(nx, 4, P) + 2 * A * nx * nx * den * den + pow(den, 4, P))
        ) % P == 0:
            projective_curve_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8331",
        "theorem": "ECDLP.R366.H2",
        "p": P,
        "d": D,
        "a": A,
        "p_is_prime": p_prime,
        "d_non_square": d_nonsquare,
        "basepoint_on_curve": g_on,
        "tests": NUM_TESTS,
        "self_additions_on_curve_ok": self_on_curve_ok,
        "self_additions_match_scalar_mul_ok": scalar_match_ok,
        "projective_curve_equation_ok": projective_curve_ok,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and self_on_curve_ok == NUM_TESTS
            and scalar_match_ok == NUM_TESTS
            and projective_curve_ok == NUM_TESTS
        ),
    }
    print("T-8331 Jacobi quartic unified doubling verifier: 50 self-additions on y^2=5x^4+6x^2+1 mod 1000003.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

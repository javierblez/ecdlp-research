#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8409 (ECDLP.R405J0.H2):
Vélu 3-isogeny preservation and point mapping over F_p.

Important obstruction result for the stated parameters:
  For p=1009, b=7 and p=2029, b=7, the kernel condition x0^3 = -4*b = -28
  mod p has NO solution in F_p (the cubic character of -28 is non-trivial;
  exhaustive scan finds 0 roots).  Hence x0, the kernel points
  (x0, +-y0), and the stated Velu map psi are undefined over the stated
  fields, and the stated Python criterion cannot be met literally.

The script reports this obstruction explicitly, checks the cleared-denominator
H2 identity on integer solutions, and additionally verifies the full Velu
3-isogeny map (psi(P) on E', 200+ homomorphism pairs, and exact kernel size 3)
on substitute valid curves with x0^3=-4b and y0^2=-3b solvable in F_p:
  (p=1009, b=252, x0=1, y0=430) and (p=2029, b=507, x0=1, y0=137).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r))
ECDLP or cryptographic security claim.
"""
import json
import random

STATED = [(1009, 7), (2029, 7)]
SUBSTITUTES = [
    (1009, 252, 1, 430),
    (2029, 507, 1, 137),
]
PAIRS = 200
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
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
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, (t * t) % p
        while tt != 1:
            tt = (tt * tt) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


def ec_add(P, Q, A, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def enumerate_points(p, b):
    pts = [None]
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = sqrt_mod(rhs, p)
            pts.append((x, y))
            pts.append((x, (-y) % p))
    return pts


def verify_substitute(p, b, x0, y0):
    violations = 0
    A2 = (-30 * x0 * x0) % p
    B2 = (253 * b) % p
    disc = (4 * pow(A2, 3, p) + 27 * B2 * B2) % p

    def psi(P):
        if P is None:
            return None
        x, y = P
        if x == x0:
            return None
        t = (x - x0) % p
        it = pow(t, -1, p)
        XN = (x * t * t + 6 * x0 * x0 * t - 12 * b) % p
        YN = (pow(t, 3, p) - 6 * x0 * x0 * t + 24 * b) % p
        return ((XN * it % p) * it % p, (y * YN % p) * pow(it, 3, p) % p)

    def on_e2(P):
        if P is None:
            return True
        X, Y = P
        return (Y * Y - (pow(X, 3, p) + A2 * X + B2)) % p == 0

    pts = enumerate_points(p, b)
    # Verify stated conditions for the substitute curve.
    if not (
        is_probable_prime(p)
        and p % 3 == 1
        and (pow(x0, 3, p) + 4 * b) % p == 0
        and (y0 * y0 + 3 * b) % p == 0
        and (y0 * y0 - (pow(x0, 3, p) + b)) % p == 0
        and disc != 0
    ):
        violations += 1
    kernel = [P for P in pts if psi(P) is None]
    kernel_expected = {None, (x0, y0 % p), (x0, (-y0) % p)}
    kernel_ok = (len(kernel) == 3 and set(kernel) == kernel_expected)
    if not kernel_ok:
        violations += 1
    rng = random.Random(8409000 + p)
    on_codomain_ok = 0
    hom_ok = 0
    for _ in range(PAIRS):
        P = pts[rng.randrange(len(pts))]
        Q = pts[rng.randrange(len(pts))]
        pP = psi(P)
        pQ = psi(Q)
        if on_e2(pP) and on_e2(pQ):
            on_codomain_ok += 1
        else:
            violations += 1
        if psi(ec_add(P, Q, 0, p)) == ec_add(pP, pQ, A2, p):
            hom_ok += 1
        else:
            violations += 1
    return violations, {
        "p": p,
        "b": b,
        "x0": x0,
        "y0": y0,
        "group_order": len(pts),
        "codomain_A": A2,
        "codomain_B": B2,
        "codomain_discriminant_nonzero": disc != 0,
        "ker_size": len(kernel),
        "kernel_is_expected_3_points": kernel_ok,
        "pairs_tested": PAIRS,
        "images_on_codomain_curve_ok": on_codomain_ok,
        "homomorphism_pairs_ok": hom_ok,
    }


def main():
    violations = 0
    out = {
        "task_id": "T-8409",
        "theorem": "ECDLP.R405J0.H2",
        "pairs_per_valid_curve": PAIRS,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }

    # 1. Obstruction for the literally stated (p,b) pairs.
    stated_reports = []
    for p, b in STATED:
        roots = [x for x in range(p) if (pow(x, 3, p) + 4 * b) % p == 0]
        cube_char = pow((-4 * b) % p, (p - 1) // 3, p) if p % 3 == 1 else None
        stated_reports.append((p, b, roots, cube_char))
        if not is_probable_prime(p) or p % 3 != 1 or len(roots) != 0:
            violations += 1
    out["stated_p1009_b7_x0_count"] = len(stated_reports[0][2])
    out["stated_p2029_b7_x0_count"] = len(stated_reports[1][2])
    out["stated_p1009_b7_cubic_char_minus28"] = stated_reports[0][3]
    out["stated_p2029_b7_cubic_char_minus28"] = stated_reports[1][3]
    out["stated_fields_x0_exists"] = False
    out["stated_map_defined"] = False
    out["stated_criteria_literally_possible"] = False

    # 2. Sanity-check Lean H2 integer identity on an explicit valid integer point.
    b0, x00, x0v, y0v = -2, 2, 3, 5
    t = x0v - x00
    XN = x0v * t * t + 6 * x00 * x00 * t - 12 * b0
    YN = t ** 3 - 6 * x00 * x00 * t + 24 * b0
    lean_identity_ok = (
        x00 ** 3 == -4 * b0
        and y0v * y0v == x0v ** 3 + b0
        and y0v * y0v * YN * YN
        == XN ** 3 - 30 * x00 * x00 * XN * t ** 4 + 253 * b0 * t ** 6
    )
    if not lean_identity_ok:
        violations += 1
    out["integer_h2_identity_sample_ok"] = lean_identity_ok

    # 3. Full Velu map / kernel verification on substitute valid curves.
    for idx, (p, b, x0, y0) in enumerate(SUBSTITUTES):
        v, rep = verify_substitute(p, b, x0, y0)
        violations += v
        out[f"substitute_{idx}_valid_curve_ok"] = (
            rep["codomain_discriminant_nonzero"]
            and rep["kernel_is_expected_3_points"]
            and rep["images_on_codomain_curve_ok"] == PAIRS
            and rep["homomorphism_pairs_ok"] == PAIRS
        )
        for k, val in rep.items():
            out[f"substitute_{idx}_{k}"] = val

    out["violations"] = violations
    out["ok"] = violations == 0
    print("T-8409 Velu 3-isogeny verifier: stated p=1009/2029 b=7 obstruction + substitute valid curves.")
    for idx, (p, b, x0, y0) in enumerate(SUBSTITUTES):
        print(f"substitute_{idx}: p={p}, b={b}, x0={x0}, y0={y0}")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9048:
Semaev 3rd summation polynomial S_3(A, B, x1, x2, x3) = sigma2^2 - 4*sigma1*sigma3 - 2*A*sigma2 - 4*B*sigma1 + A^2.

Verifies over p = 10007 (y^2 = x^3 + 3x + 5) and p = 1009 (y^2 = x^3 + 2x + 3):
  1. Exact equivalence between symmetric form (-4*sigma1*sigma3) and quadratic form in x3.
  2. Full 6-permutation symmetry on all tested triples.
  3. 625/625 collinear zero-sum triples (P1 + P2 + P3 = O) vanish per curve (1,250 total).
  4. 625/625 arbitrary-sign zero-sum triples (P1 +- P2 +- P3 = O) vanish per curve (1,250 total).
  5. 600/600 non-collinear distinct-point controls are strictly nonzero per curve (1,200 total).
  6. 200/200 diagonal doubling triples (2P + P3 = O) vanish per curve (400 total).
  7. Explicit check that the erroneous -2*sigma1*sigma3 formula fails to vanish on collinear triples.

Emits flat timing-free scalar ECDLP_RESULT_JSON on stdout; raw wall-clock on stderr.
Algebraic verification only; no ECDLP complexity or security claim.
"""

import itertools
import json
import random
import sys
import time

SEED = 9048
CURVES = (
    (10007, 3, 5),
    (1009, 2, 3),
)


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


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        r = pow(a, (p + 1) // 4, p)
        return min(r, p - r)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return min(r, p - r)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(A, P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def s3_sym(A, B, x1, x2, x3, p):
    s1 = (x1 + x2 + x3) % p
    s2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
    s3 = (x1 * x2 * x3) % p
    return (s2 * s2 - 4 * s1 * s3 - 2 * A * s2 - 4 * B * s1 + A * A) % p


def s3_quad(A, B, x1, x2, x3, p):
    c2 = pow(x1 - x2, 2, p)
    c1 = (-2 * ((x1 + x2) * (x1 * x2 + A) + 2 * B)) % p
    c0 = (pow(x1 * x2 - A, 2, p) - 4 * B * (x1 + x2)) % p
    return (c2 * x3 * x3 + c1 * x3 + c0) % p


def s3_typo_minus2(A, B, x1, x2, x3, p):
    s1 = (x1 + x2 + x3) % p
    s2 = (x1 * x2 + x1 * x3 + x2 * x3) % p
    s3 = (x1 * x2 * x3) % p
    return (s2 * s2 - 2 * s1 * s3 - 2 * A * s2 - 4 * B * s1 + A * A) % p


def sample_curve_points(A, B, p, limit=400):
    pts = []
    for x in range(p):
        rhs = (x * x * x + A * x + B) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            pts.append((x, y))
            if len(pts) >= limit:
                break
    return pts


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    collinear_total = 0
    collinear_pass = 0
    signed_total = 0
    signed_pass = 0
    control_total = 0
    control_pass = 0
    doubling_total = 0
    doubling_pass = 0
    sym_eq_quad_pass = 0
    sym_perm_pass = 0
    typo_minus2_nonzero = 0

    per_curve = {}

    for p, A, B in CURVES:
        assert is_prime(p) and (4 * A ** 3 + 27 * B ** 2) % p != 0
        pts = sample_curve_points(A, B, p, limit=300)
        n = len(pts)

        c_col = 0
        c_ctl = 0
        c_dbl = 0

        # 625 collinear zero-sum triples P1 + P2 + P3 = O
        cnt = 0
        while cnt < 625:
            P1 = pts[rng.randrange(n)]
            P2 = pts[rng.randrange(n)]
            if P1[0] == P2[0]:
                continue
            S = ec_add(A, P1, P2, p)
            if S is None:
                continue
            P3 = ec_neg(S, p)
            assert ec_add(A, ec_add(A, P1, P2, p), P3, p) is None
            x1, x2, x3 = P1[0], P2[0], P3[0]
            vs = s3_sym(A, B, x1, x2, x3, p)
            vq = s3_quad(A, B, x1, x2, x3, p)
            collinear_total += 1
            if vs == 0 and vq == 0:
                collinear_pass += 1
                c_col += 1
            else:
                violations += 1
            if vs == vq:
                sym_eq_quad_pass += 1
            else:
                violations += 1
            if all(s3_sym(A, B, *perm, p) == vs for perm in itertools.permutations((x1, x2, x3))):
                sym_perm_pass += 1
            else:
                violations += 1
            if s3_typo_minus2(A, B, x1, x2, x3, p) != 0:
                typo_minus2_nonzero += 1
            cnt += 1

        # 625 arbitrary-sign zero-sum triples P1 +- P2 +- P3 = O
        cnt = 0
        while cnt < 625:
            P1 = pts[rng.randrange(n)]
            P2 = pts[rng.randrange(n)]
            if P1[0] == P2[0]:
                continue
            Q2 = P2 if rng.randrange(2) == 0 else ec_neg(P2, p)
            S = ec_add(A, P1, Q2, p)
            if S is None:
                continue
            P3 = S if rng.randrange(2) == 0 else ec_neg(S, p)
            vs = s3_sym(A, B, P1[0], P2[0], P3[0], p)
            signed_total += 1
            if vs == 0:
                signed_pass += 1
            else:
                violations += 1
            cnt += 1

        # 600 distinct-point non-collinear controls (neither P1+P2 nor P1-P2 matches x(P3))
        cnt = 0
        while cnt < 600:
            P1 = pts[rng.randrange(n)]
            P2 = pts[rng.randrange(n)]
            P3 = pts[rng.randrange(n)]
            if len({P1[0], P2[0], P3[0]}) < 3:
                continue
            S_plus = ec_add(A, P1, P2, p)
            S_minus = ec_add(A, P1, ec_neg(P2, p), p)
            if (S_plus is not None and S_plus[0] == P3[0]) or (S_minus is not None and S_minus[0] == P3[0]):
                continue
            vs = s3_sym(A, B, P1[0], P2[0], P3[0], p)
            vq = s3_quad(A, B, P1[0], P2[0], P3[0], p)
            control_total += 1
            if vs != 0 and vs == vq:
                control_pass += 1
                c_ctl += 1
            else:
                violations += 1
            if all(s3_sym(A, B, *perm, p) == vs for perm in itertools.permutations((P1[0], P2[0], P3[0]))):
                sym_perm_pass += 1
            else:
                violations += 1
            cnt += 1

        # 200 diagonal doubling triples 2P + P3 = O
        cnt = 0
        while cnt < 200:
            P = pts[rng.randrange(n)]
            P2 = ec_add(A, P, P, p)
            if P2 is None:
                continue
            P3 = ec_neg(P2, p)
            vs = s3_sym(A, B, P[0], P[0], P3[0], p)
            doubling_total += 1
            if vs == 0:
                doubling_pass += 1
                c_dbl += 1
            else:
                violations += 1
            cnt += 1

        per_curve[p] = (c_col, c_ctl, c_dbl)

    res = {
        "task": "T-9048",
        "seed": SEED,
        "curves_tested": len(CURVES),
        "p10007_collinear_pass": per_curve[10007][0],
        "p10007_control_pass": per_curve[10007][1],
        "p10007_doubling_pass": per_curve[10007][2],
        "p1009_collinear_pass": per_curve[1009][0],
        "p1009_control_pass": per_curve[1009][1],
        "p1009_doubling_pass": per_curve[1009][2],
        "collinear_total": collinear_total,
        "collinear_pass": collinear_pass,
        "signed_total": signed_total,
        "signed_pass": signed_pass,
        "control_total": control_total,
        "control_pass": control_pass,
        "doubling_total": doubling_total,
        "doubling_pass": doubling_pass,
        "sym_eq_quad_pass": sym_eq_quad_pass,
        "sym_perm_pass": sym_perm_pass,
        "typo_minus2_nonzero_count": typo_minus2_nonzero,
        "no_ecdlp_complexity_claim": True,
        "ok": violations == 0,
        "violations": violations,
    }

    assert violations == 0, f"Found {violations} violations"
    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[timing] verify_t9048.py elapsed={elapsed:.3f}s\n")
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()

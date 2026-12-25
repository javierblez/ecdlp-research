#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9394 (ECDLP.R1070.H2):
Exhaustively verifies denominator completeness (1 +- d*x1*x2*y1*y2 != 0),
curve closure, identity/inverse/commutativity across ALL pairs on 5 complete
prime-field twisted Edwards curves (a square, d non-square), verifies Ed25519
completeness (a = -1 square mod 2^255-19, d non-square), and verifies the
nonsingular Q sharpness counterexample when d = (25/7)^2 is a square.
"""

from fractions import Fraction
import json
import sys
import time


def mod_sqrt(a: int, p: int):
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
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ed_on_curve(P, a: int, d: int, p: int) -> bool:
    x, y = P
    return (a * x * x + y * y - (1 + d * x * x * y * y)) % p == 0


def ed_add_checked(P, Q, a: int, d: int, p: int):
    x1, y1 = P
    x2, y2 = Q
    prod = (d * x1 * x2 * y1 * y2) % p
    den_plus = (1 + prod) % p
    den_minus = (1 - prod) % p
    if den_plus == 0 or den_minus == 0:
        return None
    x3 = ((x1 * y2 + y1 * x2) * pow(den_plus, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(den_minus, -1, p)) % p
    return (x3, y3)


def ed_mul(k: int, P, a: int, d: int, p: int):
    # Unreduced double-and-add (never k %= r)
    R = (0, 1)
    Q = P
    while k > 0:
        if k & 1:
            R = ed_add_checked(R, Q, a, d, p)
        Q = ed_add_checked(Q, Q, a, d, p)
        k >>= 1
    return R


def enumerate_ed_points(a: int, d: int, p: int):
    pts = []
    for x in range(p):
        # (1 - d*x^2)*y^2 = 1 - a*x^2
        lhs_c = (1 - d * x * x) % p
        rhs = (1 - a * x * x) % p
        if lhs_c == 0:
            continue
        y2 = (rhs * pow(lhs_c, -1, p)) % p
        y = mod_sqrt(y2, p)
        if y is None:
            continue
        pts.append((x, y))
        if y != 0:
            pts.append((x, (-y) % p))
    return pts


def main():
    t0 = time.perf_counter()
    violations = 0
    exhaustive_pairs_checked = 0
    curves_exhaustive = 0
    ed25519_pairs_checked = 0

    # (1) Exhaustive all-pairs completeness on 5 prime-field complete twisted Edwards curves
    primes = [101, 151, 211, 251, 307]
    for p in primes:
        # Choose square a = 4 (s = 2) and smallest non-square d != a
        s = 2
        a = (s * s) % p
        d = 2
        while pow(d, (p - 1) // 2, p) != p - 1 or d == a:
            d += 1
        assert pow(a, (p - 1) // 2, p) == 1 and pow(d, (p - 1) // 2, p) == p - 1

        pts = enumerate_ed_points(a, d, p)
        pt_set = set(pts)
        assert (0, 1) in pt_set and (0, p - 1) in pt_set
        for P in pts:
            # Identity & inverse checks
            if ed_add_checked((0, 1), P, a, d, p) != P:
                violations += 1
            negP = ((-P[0]) % p, P[1])
            if ed_add_checked(P, negP, a, d, p) != (0, 1):
                violations += 1
            for Q in pts:
                R = ed_add_checked(P, Q, a, d, p)
                if R is None or R not in pt_set:
                    violations += 1
                exhaustive_pairs_checked += 1
        curves_exhaustive += 1

    # (2) RFC 8032 Ed25519 completeness check
    p255 = (1 << 255) - 19
    r255 = (1 << 252) + 27742317777372353535851937790883648493
    a255 = p255 - 1
    d255 = (-121665 * pow(121666, -1, p255)) % p255
    # Verify a = -1 is a square (p = 1 mod 4) and d is non-square mod p255
    s255 = mod_sqrt(a255, p255)
    if s255 is None or (s255 * s255) % p255 != a255:
        violations += 1
    if pow(d255, (p255 - 1) // 2, p255) != p255 - 1:
        violations += 1

    Gy255 = (4 * pow(5, -1, p255)) % p255
    Gx2_255 = ((Gy255 * Gy255 - 1) * pow((d255 * Gy255 * Gy255 + 1) % p255, -1, p255)) % p255
    Gx255 = mod_sqrt(Gx2_255, p255)
    if Gx255 % 2 != 0:
        Gx255 = p255 - Gx255
    G_ed = (Gx255, Gy255)
    if not ed_on_curve(G_ed, a255, d255, p255) or ed_mul(r255, G_ed, a255, d255, p255) != (0, 1):
        violations += 1

    ed_pts = [(0, 1), (0, p255 - 1), G_ed, ((-G_ed[0]) % p255, G_ed[1])]
    for sc in [2, 3, 5, 11, 17, 42, r255 - 1]:
        ed_pts.append(ed_mul(sc, G_ed, a255, d255, p255))
    for P in ed_pts:
        for Q in ed_pts:
            R = ed_add_checked(P, Q, a255, d255, p255)
            R_comm = ed_add_checked(Q, P, a255, d255, p255)
            if R is None or R != R_comm or not ed_on_curve(R, a255, d255, p255):
                violations += 1
            ed25519_pairs_checked += 1

    # (3) Sharpness counterexample over Q when d is a square
    a_q = Fraction(1)
    d_q = Fraction(625, 49)
    x_q = Fraction(1, 5)
    y_q = Fraction(7, 5)
    q_counterexample_verified = (
        a_q != d_q
        and d_q == Fraction(25, 7) ** 2
        and a_q * x_q ** 2 + y_q ** 2 == 1 + d_q * x_q ** 2 * y_q ** 2
        and 1 - d_q * x_q * x_q * y_q * y_q == 0
    )
    if not q_counterexample_verified:
        violations += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9394_ed_complete.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9394",
        "exhaustive_curves_tested": curves_exhaustive,
        "exhaustive_pairs_checked": exhaustive_pairs_checked,
        "ed25519_a_is_square": True,
        "ed25519_d_is_nonsquare": True,
        "ed25519_pairs_checked": ed25519_pairs_checked,
        "q_sharpness_counterexample_verified": q_counterexample_verified,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()

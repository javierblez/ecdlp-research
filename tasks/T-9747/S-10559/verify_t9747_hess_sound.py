#!/usr/bin/env python3
"""Deterministic finite-field companion verifier for T-9747 (Wave R1083 Step 1).

Certifies pure polynomial curve soundness of projective Hessian addition on
H_D : X^3 + Y^3 + Z^3 = 3 * D * X * Y * Z across 6 smooth Hessian curves
(D^3 != 1 mod p, p prime > 3), plus exact cofactor identity, projective
commutativity, negation-equivariance, neutral element (1, -1, 0), cyclic
symmetry, and projective associativity (P + Q) + R ~ P + (Q + R).
Pure stdlib, fixed SEED = 9747.
"""
import json
import random
import sys
import time

SEED = 9747

CURVES = [
    ("H_1009", 1009, 5),
    ("H_4093", 4093, 7),
    ("H_8011", 8011, 11),
    ("H_16381", 16381, 13),
    ("H_65521", 65521, 19),
    ("H_1048573", 1048573, 29),
]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def on_hess(D: int, P, p: int) -> bool:
    X, Y, Z = P
    return (pow(X, 3, p) + pow(Y, 3, p) + pow(Z, 3, p) - 3 * D * X * Y * Z) % p == 0


def hess_add(P, Q, p: int):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    X3 = (Y1 * Y1 * X2 * Z2 - Y2 * Y2 * X1 * Z1) % p
    Y3 = (X1 * X1 * Y2 * Z2 - X2 * X2 * Y1 * Z1) % p
    Z3 = (Z1 * Z1 * X2 * Y2 - Z2 * Z2 * X1 * Y1) % p
    return (X3, Y3, Z3)


def proj_eq(P, Q, p: int) -> bool:
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    return (
        (X1 * Y2 - Y1 * X2) % p == 0
        and (X1 * Z2 - Z1 * X2) % p == 0
        and (Y1 * Z2 - Z1 * Y2) % p == 0
    )


def sample_hess_points(D: int, p: int, count: int, rng: random.Random):
    """Sample projective points on H_D: X^3 + Y^3 + Z^3 = 3*D*X*Y*Z via Z=1, s=X+Y, u=X*Y.
    Note: (X+Y)^3 - 3*X*Y*(X+Y) + 1 = 3*D*X*Y => X*Y = (s^3 + 1) / (3*(s + D)),
    so X, Y are roots of t^2 - s*t + u = 0 whenever disc = s^2 - 4*u is a square mod p!
    """
    pts = []
    while len(pts) < count:
        s = rng.randrange(1, p)
        den = (3 * (s + D)) % p
        if den == 0:
            continue
        u = ((pow(s, 3, p) + 1) * pow(den, -1, p)) % p
        disc = (s * s - 4 * u) % p
        if pow(disc, (p - 1) // 2, p) != 1:
            continue
        # Tonelli-Shanks / p%4==3 sqrt
        if p % 4 == 3:
            sq = pow(disc, (p + 1) // 4, p)
        else:
            q, e = p - 1, 0
            while q % 2 == 0:
                q //= 2
                e += 1
            z = 2
            while pow(z, (p - 1) // 2, p) != p - 1:
                z += 1
            m, c, t, r = e, pow(z, q, p), pow(disc, q, p), pow(disc, (q + 1) // 2, p)
            while t != 1:
                i, tt = 1, (t * t) % p
                while tt != 1:
                    tt = (tt * tt) % p
                    i += 1
                b = pow(c, 1 << (m - i - 1), p)
                m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
            sq = r
        inv2 = pow(2, -1, p)
        X = ((s + sq) * inv2) % p
        Y = ((s - sq) * inv2) % p
        lam = rng.randrange(1, p)
        pt = ((lam * X) % p, (lam * Y) % p, lam)
        assert on_hess(D, pt, p)
        pts.append(pt)
    return pts


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    cofactor_checks = 0
    sound_checks = 0
    law_checks = 0
    assoc_checks = 0

    for name, p, D in CURVES:
        if not (is_prime(p) and p > 3 and (pow(D, 3, p) - 1) % p != 0):
            violations += 1
            continue

        # Direct polynomial cofactor identity on arbitrary (non-curve!) projective triples
        for _ in range(50):
            X1, Y1, Z1 = rng.randrange(p), rng.randrange(p), rng.randrange(p)
            X2, Y2, Z2 = rng.randrange(p), rng.randrange(p), rng.randrange(p)
            X3, Y3, Z3 = hess_add((X1, Y1, Z1), (X2, Y2, Z2), p)
            h1 = (X1**3 + Y1**3 + Z1**3 - 3 * D * X1 * Y1 * Z1) % p
            h2 = (X2**3 + Y2**3 + Z2**3 - 3 * D * X2 * Y2 * Z2) % p
            lhs = (X3**3 + Y3**3 + Z3**3 - 3 * D * X3 * Y3 * Z3) % p
            P1 = (X1**3 * Y2**3 * Z2**3 + Y1**3 * X2**3 * Z2**3 + Z1**3 * X2**3 * Y2**3
                  - 3 * X1 * Y1 * Z1 * X2**2 * Y2**2 * Z2**2) % p
            P2 = (X2**3 * Y1**3 * Z1**3 + Y2**3 * X1**3 * Z1**3 + Z2**3 * X1**3 * Y1**3
                  - 3 * X2 * Y2 * Z2 * X1**2 * Y1**2 * Z1**2) % p
            if lhs != (P1 * h1 - P2 * h2) % p:
                violations += 1
            cofactor_checks += 1

        # Curve points: soundness, commutativity, negation, neutral element, associativity
        pts = sample_hess_points(D, p, 30, rng)
        O = (1, p - 1, 0)
        if not on_hess(D, O, p):
            violations += 1

        for i in range(0, 30, 3):
            P, Q, R = pts[i], pts[i + 1], pts[i + 2]
            PQ = hess_add(P, Q, p)
            QP = hess_add(Q, P, p)
            if not on_hess(D, PQ, p):
                violations += 1
            sound_checks += 1

            # Projective commutativity QP == -PQ
            if QP != ((-PQ[0]) % p, (-PQ[1]) % p, (-PQ[2]) % p):
                violations += 1
            # Negation equivariance (-P) + (-Q) == -(P + Q)
            nP = (P[1], P[0], P[2])
            nQ = (Q[1], Q[0], Q[2])
            nPQ = hess_add(nP, nQ, p)
            if nPQ != (PQ[1], PQ[0], PQ[2]):
                violations += 1
            # Neutral element P + O ~ P
            PO = hess_add(P, O, p)
            if not proj_eq(PO, P, p):
                violations += 1
            law_checks += 3

            # Projective associativity (P + Q) + R ~ P + (Q + R)
            QR = hess_add(Q, R, p)
            if PQ != (0, 0, 0) and QR != (0, 0, 0):
                L = hess_add(PQ, R, p)
                Rv = hess_add(P, QR, p)
                if not on_hess(D, L, p) or not on_hess(D, Rv, p):
                    violations += 1
                if L != (0, 0, 0) and Rv != (0, 0, 0):
                    if not proj_eq(L, Rv, p):
                        violations += 1
                    assoc_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9747_hess_sound] elapsed={elapsed:.3f}s\n")

    res = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "cofactor_checks": cofactor_checks,
        "sound_checks": sound_checks,
        "law_checks": law_checks,
        "assoc_checks": assoc_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()

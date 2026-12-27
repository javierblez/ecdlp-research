#!/usr/bin/env python3
"""Deterministic finite-field companion verifier for T-9748 (Wave R1083 Step 2).

Certifies exact coordinate anti-symmetry hessAdd(Q, P) = -hessAdd(P, Q),
projective cross-product equivalence ProjEq, homogeneous-negation OnHess
invariance, and exact affine-ratio equality (X3/Z3, Y3/Z3) across 6 smooth
Hessian curves over prime fields (p > 3). Pure stdlib, fixed SEED = 9748.
"""
import json
import random
import sys
import time

SEED = 9748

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
    coord_comm_checks = 0
    projeq_checks = 0
    affine_ratio_checks = 0

    for name, p, D in CURVES:
        if not (is_prime(p) and p > 3 and (pow(D, 3, p) - 1) % p != 0):
            violations += 1
            continue
        pts = sample_hess_points(D, p, 40, rng)
        for i in range(0, 40, 2):
            P, Q = pts[i], pts[i + 1]
            PQ = hess_add(P, Q, p)
            QP = hess_add(Q, P, p)
            if QP != ((-PQ[0]) % p, (-PQ[1]) % p, (-PQ[2]) % p):
                violations += 1
            if not on_hess(D, PQ, p) or not on_hess(D, QP, p):
                violations += 1
            coord_comm_checks += 3

            if not proj_eq(PQ, QP, p):
                violations += 1
            projeq_checks += 1

            if PQ[2] != 0:
                invZ1 = pow(PQ[2], -1, p)
                invZ2 = pow(QP[2], -1, p)
                if (PQ[0] * invZ1) % p != (QP[0] * invZ2) % p:
                    violations += 1
                if (PQ[1] * invZ1) % p != (QP[1] * invZ2) % p:
                    violations += 1
                affine_ratio_checks += 2

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9748_hess_comm] elapsed={elapsed:.3f}s\n")

    res = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_tested": len(CURVES),
        "coord_comm_checks": coord_comm_checks,
        "projeq_checks": projeq_checks,
        "affine_ratio_checks": affine_ratio_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()

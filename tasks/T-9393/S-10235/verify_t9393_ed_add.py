#!/usr/bin/env python3
"""
T-9393 (ECDLP.R1070.H1): Companion deterministic verifier for twisted Edwards
unified addition soundness, d-free doubling, projective addition closure, and
Ed25519 RFC 8032 prime-subgroup unreduced certification.

Pure-stdlib, deterministic (SEED=9393), flat timing-free ECDLP_RESULT_JSON.
"""

import json
import random
import sys
import time

SEED = 9393

# RFC 8032 Ed25519 parameters
ED25519_P = (1 << 255) - 19
ED25519_A = (-1) % ED25519_P
ED25519_D = (-121665 * pow(121666, -1, ED25519_P)) % ED25519_P
ED25519_R = (1 << 252) + 27742317777372353535851937790883648493
ED25519_BY = (4 * pow(5, -1, ED25519_P)) % ED25519_P
# RFC 8032 canonical even x-coordinate for B
ED25519_BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202


def ed_on_curve(P, a: int, d: int, p: int) -> bool:
    x, y = P
    return (a * x * x + y * y - (1 + d * x * x * y * y)) % p == 0


def ed_neg(P, p: int):
    return ((-P[0]) % p, P[1] % p)


def ed_add_affine(P, Q, a: int, d: int, p: int):
    x1, y1 = P
    x2, y2 = Q
    t = (d * x1 * x2 * y1 * y2) % p
    d1 = (1 + t) % p
    d2 = (1 - t) % p
    if d1 == 0 or d2 == 0:
        return None
    x3 = ((x1 * y2 + y1 * x2) * pow(d1, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(d2, -1, p)) % p
    return (x3, y3)


def ed_dbl_dfree(P, a: int, p: int):
    x, y = P
    s = (a * x * x + y * y) % p
    t = (2 - s) % p
    if s == 0 or t == 0:
        return None
    x3 = ((2 * x * y) * pow(s, -1, p)) % p
    y3 = ((y * y - a * x * x) * pow(t, -1, p)) % p
    return (x3, y3)


def ed_proj_on_curve(P, a: int, d: int, p: int) -> bool:
    X, Y, Z = P
    Z2 = (Z * Z) % p
    Z4 = (Z2 * Z2) % p
    X2 = (X * X) % p
    Y2 = (Y * Y) % p
    return (a * X2 * Z2 + Y2 * Z2 - (Z4 + d * X2 * Y2)) % p == 0


def ed_proj_add(P1, P2, a: int, d: int, p: int):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    A = (Z1 * Z2) % p
    B = (A * A) % p
    C = (X1 * X2) % p
    D = (Y1 * Y2) % p
    E = (d * C * D) % p
    F_ = (B - E) % p
    G = (B + E) % p
    X3 = (A * F_ * (((X1 + Y1) * (X2 + Y2) - C - D) % p)) % p
    Y3 = (A * G * ((D - a * C) % p)) % p
    Z3 = (F_ * G) % p
    return (X3, Y3, Z3)


def ed_mul_unreduced(k: int, P, a: int, d: int, p: int):
    """Strictly unreduced projective double-and-add (never k %= r)."""
    if k == 0:
        return (0, 1)
    if k < 0:
        return ed_mul_unreduced(-k, ed_neg(P, p), a, d, p)
    R = (0, 1, 1)
    Q = (P[0] % p, P[1] % p, 1)
    n = k
    while n > 0:
        if n & 1:
            R = ed_proj_add(R, Q, a, d, p)
        Q = ed_proj_add(Q, Q, a, d, p)
        n >>= 1
    invZ = pow(R[2], -1, p)
    return ((R[0] * invZ) % p, (R[1] * invZ) % p)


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


def enumerate_ed_points(a: int, d: int, p: int):
    pts = []
    for y in range(p):
        num = (1 - y * y) % p
        den = (a - d * y * y) % p
        if den == 0:
            continue
        x2 = (num * pow(den, -1, p)) % p
        x = mod_sqrt(x2, p)
        if x is None:
            continue
        pts.append((x, y))
        if x != 0:
            pts.append(((-x) % p, y))
    return pts


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # ---- 1. Ed25519 (RFC 8032) unreduced certification & algebraic laws ----
    B = (ED25519_BX, ED25519_BY)
    p, a, d, r = ED25519_P, ED25519_A, ED25519_D, ED25519_R
    ed25519_base_on_curve = ed_on_curve(B, a, d, p)
    ed25519_rB_is_zero = (ed_mul_unreduced(r, B, a, d, p) == (0, 1))
    ed25519_rm1B_is_negB = (ed_mul_unreduced(r - 1, B, a, d, p) == ed_neg(B, p))
    if not (ed25519_base_on_curve and ed25519_rB_is_zero and ed25519_rm1B_is_negB):
        violations += 1

    ed25519_pair_checks = 0
    for _ in range(100):
        k1 = rng.randrange(1, r)
        k2 = rng.randrange(1, r)
        P1 = ed_mul_unreduced(k1, B, a, d, p)
        P2 = ed_mul_unreduced(k2, B, a, d, p)
        S_aff = ed_add_affine(P1, P2, a, d, p)
        if S_aff is None or not ed_on_curve(S_aff, a, d, p):
            violations += 1
            continue
        # Check commutativity, negation equivariance, order-2 shift, projective equivalence
        if ed_add_affine(P2, P1, a, d, p) != S_aff:
            violations += 1
        if ed_add_affine(ed_neg(P1, p), ed_neg(P2, p), a, d, p) != ed_neg(S_aff, p):
            violations += 1
        if ed_add_affine((0, p - 1), P1, a, d, p) != ((-P1[0]) % p, (-P1[1]) % p):
            violations += 1
        if ed_add_affine(P1, ed_neg(P1, p), a, d, p) != (0, 1):
            violations += 1
        # Check d-free doubling matches unified doubling
        D_uni = ed_add_affine(P1, P1, a, d, p)
        D_dfree = ed_dbl_dfree(P1, a, p)
        if D_uni != D_dfree or not ed_on_curve(D_dfree, a, d, p):
            violations += 1
        # Check projective addition closure & affine match
        z1 = rng.randrange(1, p)
        z2 = rng.randrange(1, p)
        Pr1 = ((P1[0] * z1) % p, (P1[1] * z1) % p, z1)
        Pr2 = ((P2[0] * z2) % p, (P2[1] * z2) % p, z2)
        Pr3 = ed_proj_add(Pr1, Pr2, a, d, p)
        if not ed_proj_on_curve(Pr3, a, d, p):
            violations += 1
        invZ3 = pow(Pr3[2], -1, p)
        if ((Pr3[0] * invZ3) % p, (Pr3[1] * invZ3) % p) != S_aff:
            violations += 1
        ed25519_pair_checks += 1

    # ---- 2. Exhaustive & sampled pair tests on 5 prime-field twisted Edwards curves ----
    # Includes both complete (a sq, d non-sq) and incomplete (d sq) curves
    curve_specs = [
        (101, 1, 2),    # p=101: a=1 sq, d=2 non-sq (complete)
        (101, 1, 4),    # p=101: a=1 sq, d=4 sq (incomplete, tests denominator=0 boundary too)
        (257, 1, 3),    # p=257: a=1 sq, d=3 non-sq (complete)
        (509, -1 % 509, 2),  # p=509: a=-1 sq, d=2 non-sq (complete)
        (1009, 1, 11),  # p=1009: a=1 sq, d=11 non-sq (complete)
    ]
    small_defined_pairs_verified = 0
    small_proj_pairs_verified = 0
    small_exceptional_pairs_seen = 0
    small_dfree_dbl_verified = 0

    for cp, ca, cd in curve_specs:
        pts = enumerate_ed_points(ca, cd, cp)
        assert len(pts) >= 20
        # Full exhaustive check on p=101 curves; deterministic 2500-pair sample on larger primes
        if cp == 101:
            pairs = [(P1, P2) for P1 in pts for P2 in pts]
        else:
            pairs = [(rng.choice(pts), rng.choice(pts)) for _ in range(2500)]
        for P1 in pts:
            D_uni = ed_add_affine(P1, P1, ca, cd, cp)
            D_dfree = ed_dbl_dfree(P1, ca, cp)
            if D_uni is not None:
                if D_dfree != D_uni or not ed_on_curve(D_uni, ca, cd, cp):
                    violations += 1
                else:
                    small_dfree_dbl_verified += 1
        for P1, P2 in pairs:
            S_aff = ed_add_affine(P1, P2, ca, cd, cp)
            Pr3 = ed_proj_add((P1[0], P1[1], 1), (P2[0], P2[1], 1), ca, cd, cp)
            if not ed_proj_on_curve(Pr3, ca, cd, cp):
                violations += 1
            else:
                small_proj_pairs_verified += 1
            if S_aff is None:
                small_exceptional_pairs_seen += 1
                if Pr3[2] != 0:
                    violations += 1
            else:
                if not ed_on_curve(S_aff, ca, cd, cp):
                    violations += 1
                else:
                    small_defined_pairs_verified += 1

    print("=== T-9393 (`ECDLP.R1070.H1`): Twisted Edwards Unified Addition Soundness Verifier ===")
    print(f"Ed25519 (RFC 8032): base_on_curve={ed25519_base_on_curve}, [r]B=(0,1)={ed25519_rB_is_zero}, [r-1]B=-B={ed25519_rm1B_is_negB}")
    print(f"Ed25519 pair checks (aff+dfree+proj+comm+neg+ord2): {ed25519_pair_checks}/100")
    print(f"Small curves (5 curves): defined_pairs={small_defined_pairs_verified}, proj_pairs={small_proj_pairs_verified}, "
          f"exceptional_d_sq_pairs={small_exceptional_pairs_seen}, dfree_dbls={small_dfree_dbl_verified}")
    print(f"violations = {violations}")

    elapsed = time.perf_counter() - t0
    print(f"[stderr] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "task": "T-9393",
        "seed": SEED,
        "ed25519_base_on_curve": ed25519_base_on_curve,
        "ed25519_rB_is_zero": ed25519_rB_is_zero,
        "ed25519_rm1B_is_negB": ed25519_rm1B_is_negB,
        "ed25519_pair_checks": ed25519_pair_checks,
        "small_curves_tested": len(curve_specs),
        "small_defined_pairs_verified": small_defined_pairs_verified,
        "small_proj_pairs_verified": small_proj_pairs_verified,
        "small_exceptional_pairs_seen": small_exceptional_pairs_seen,
        "small_dfree_dbl_verified": small_dfree_dbl_verified,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

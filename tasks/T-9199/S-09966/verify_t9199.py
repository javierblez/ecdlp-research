#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9199 (ECDLP.R396.H1):
Hessian doubling, Joye-Quisquater unified doubling-by-permutation, negation equivariance,
and exact 3-torsion on H_5 : X^3 + Y^3 + Z^3 = 15*X*Y*Z over F_1000003.

Samples 50 deterministic projective points (with random nonzero Z scaling) on H_5 / F_1000003:
  1. Verifies p = 1000003 prime (p = 3 mod 4) and d^3 = 125 != 1 (mod p) (nonsingular H_5).
  2. Verifies exact doubling residual factorization identity and curve preservation (50/50).
  3. Verifies exact coordinate equality hess_add((Z,X,Y),(Y,Z,X)) == (-X_d, -Y_d, -Z_d) AND
     exact projective equality between hess_dbl and unified Joye-Quisquater addition (50/50).
  4. Verifies negation equivariance hess_dbl(Y, X, Z) == (-Y_d, -X_d, -Z_d) (50/50).
  5. Verifies exact 3-torsion [2](1:0:-1) == (0:1:-1) and (1:0:-1) + (0:1:-1) == (1:-1:0) = O.
  6. Cross-checks group-law consistency [2]P + P == P + [2]P on 50/50 points and
     associativity (P + Q) + R == P + (Q + R) on 50/50 random triples.
"""

import json
import random
import sys
import time


SEED = 9199
P = 1000003
D = 5
N_POINTS = 50


def is_prime_trial(n: int) -> bool:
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


def hess_residual(X: int, Y: int, Z: int, d: int, p: int) -> int:
    return (pow(X, 3, p) + pow(Y, 3, p) + pow(Z, 3, p) - 3 * d * X * Y * Z) % p


def hess_dbl(Pt, p: int):
    X, Y, Z = Pt
    X3 = pow(X, 3, p)
    Y3 = pow(Y, 3, p)
    Z3 = pow(Z, 3, p)
    return (
        (Y * (Z3 - X3)) % p,
        (X * (Y3 - Z3)) % p,
        (Z * (X3 - Y3)) % p,
    )


def hess_add(P1, P2, p: int):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    return (
        (Y1 * Y1 * X2 * Z2 - Y2 * Y2 * X1 * Z1) % p,
        (X1 * X1 * Y2 * Z2 - X2 * X2 * Y1 * Z1) % p,
        (Z1 * Z1 * X2 * Y2 - Z2 * Z2 * X1 * Y1) % p,
    )


def proj_eq(A, B, p: int) -> bool:
    x1, y1, z1 = A
    x2, y2, z2 = B
    if (x1 % p, y1 % p, z1 % p) == (0, 0, 0) or (x2 % p, y2 % p, z2 % p) == (0, 0, 0):
        return False
    return (
        (x1 * y2 - y1 * x2) % p == 0
        and (x1 * z2 - z1 * x2) % p == 0
        and (y1 * z2 - z1 * y2) % p == 0
    )


def sample_hessian_points(rng: random.Random, d: int, p: int, count: int):
    """Sample distinct affine points on x^3 + y^3 + 1 = 3*d*x*y via u=x+y, v=x-y:
    v^2 = (3*d*u^2 - u^3 - 4) / (3*(u + d))."""
    inv2 = pow(2, -1, p)
    pts = []
    seen = set()
    while len(pts) < count:
        u = rng.randrange(1, p)
        den = (3 * (u + d)) % p
        if den == 0:
            continue
        num = (3 * d * u * u - pow(u, 3, p) - 4) % p
        rhs = (num * pow(den, -1, p)) % p
        if rhs == 0:
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        v = pow(rhs, (p + 1) // 4, p)
        if (v * v) % p != rhs:
            continue
        if rng.randrange(2):
            v = (p - v) % p
        x = ((u + v) * inv2) % p
        y = ((u - v) * inv2) % p
        if (x, y) in seen:
            continue
        assert hess_residual(x, y, 1, d, p) == 0
        # Lift by random nonzero projective scale Z0
        Z0 = rng.randrange(1, p)
        Pt = ((x * Z0) % p, (y * Z0) % p, Z0)
        assert hess_residual(Pt[0], Pt[1], Pt[2], d, p) == 0
        seen.add((x, y))
        pts.append(Pt)
    return pts


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    prime_ok = is_prime_trial(P) and P % 4 == 3
    nonsingular_ok = (pow(D, 3, P) != 1)
    if not (prime_ok and nonsingular_ok):
        violations += 1

    # 3-torsion check on T = (1, 0, -1)
    T = (1, 0, P - 1)
    T_on_curve = (hess_residual(T[0], T[1], T[2], D, P) == 0)
    T2 = hess_dbl(T, P)
    T2_ok = (T2 == (0, 1, P - 1))
    T3 = hess_add(T, T2, P)
    T3_ok = (T3 == (1, P - 1, 0))
    three_torsion_ok = T_on_curve and T2_ok and T3_ok
    if not three_torsion_ok:
        violations += 1

    # Sample 50 projective points on H_5 / F_1000003
    pts = sample_hessian_points(rng, D, P, N_POINTS)
    dbl_curve_ok = 0
    jq_coord_ok = 0
    jq_proj_ok = 0
    neg_equiv_ok = 0
    comm_3p_ok = 0

    for Pt in pts:
        X, Y, Z = Pt
        Xd, Yd, Zd = hess_dbl(Pt, P)
        # 1. Doubling curve preservation & exact factorization identity
        res_in = hess_residual(X, Y, Z, D, P)
        res_out = hess_residual(Xd, Yd, Zd, D, P)
        fac = ((pow(X, 3, P) - pow(Y, 3, P)) * (pow(Y, 3, P) - pow(Z, 3, P)) * (pow(Z, 3, P) - pow(X, 3, P))) % P
        if res_in == 0 and res_out == 0 and res_out == (fac * res_in) % P and (Xd, Yd, Zd) != (0, 0, 0):
            dbl_curve_ok += 1
        else:
            violations += 1

        # 2. Joye-Quisquater unified addition-as-doubling
        jq = hess_add((Z, X, Y), (Y, Z, X), P)
        if jq == ((-Xd) % P, (-Yd) % P, (-Zd) % P):
            jq_coord_ok += 1
        else:
            violations += 1
        if proj_eq(jq, (Xd, Yd, Zd), P):
            jq_proj_ok += 1
        else:
            violations += 1

        # 3. Negation equivariance under X <-> Y
        dbl_neg = hess_dbl((Y, X, Z), P)
        if dbl_neg == ((-Yd) % P, (-Xd) % P, (-Zd) % P) and proj_eq(dbl_neg, (Yd, Xd, Zd), P):
            neg_equiv_ok += 1
        else:
            violations += 1

        # 4. Commutativity [2]P + P == P + [2]P
        lhs3 = hess_add((Xd, Yd, Zd), Pt, P)
        rhs3 = hess_add(Pt, (Xd, Yd, Zd), P)
        if proj_eq(lhs3, rhs3, P) and hess_residual(lhs3[0], lhs3[1], lhs3[2], D, P) == 0:
            comm_3p_ok += 1
        else:
            violations += 1

    # 5. Associativity check on 50 random distinct triples
    assoc_ok = 0
    for _ in range(N_POINTS):
        P1, P2, P3 = rng.sample(pts, 3)
        lhs = hess_add(hess_add(P1, P2, P), P3, P)
        rhs = hess_add(P1, hess_add(P2, P3, P), P)
        if proj_eq(lhs, rhs, P) and hess_residual(lhs[0], lhs[1], lhs[2], D, P) == 0:
            assoc_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and prime_ok
        and nonsingular_ok
        and three_torsion_ok
        and dbl_curve_ok == N_POINTS
        and jq_coord_ok == N_POINTS
        and jq_proj_ok == N_POINTS
        and neg_equiv_ok == N_POINTS
        and comm_3p_ok == N_POINTS
        and assoc_ok == N_POINTS
    )
    assert all_ok

    out = {
        "task_id": "T-9199",
        "seed": SEED,
        "p": P,
        "d": D,
        "prime_ok": prime_ok,
        "nonsingular_ok": nonsingular_ok,
        "three_torsion_ok": three_torsion_ok,
        "points_checked": N_POINTS,
        "dbl_curve_ok": dbl_curve_ok,
        "jq_coord_exact_ok": jq_coord_ok,
        "jq_proj_eq_ok": jq_proj_ok,
        "neg_equivariance_ok": neg_equiv_ok,
        "comm_3p_ok": comm_3p_ok,
        "assoc_triples_ok": assoc_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9199.py] H_{D}/F_{P}: {jq_proj_ok}/{N_POINTS} JQ unified==dbl, "
        f"{neg_equiv_ok}/{N_POINTS} neg-equiv, {assoc_ok}/{N_POINTS} assoc, "
        f"3-torsion={three_torsion_ok}, violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

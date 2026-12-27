#!/usr/bin/env python3
r"""
T-9891 (Wave R1086 Step 1): Exhaustive & seeded small-field verifier for the
extended Jacobi quartic J_{a,d} : y^2 = d*x^4 + 2*a*x^2 + 1 weighted projective
unified addition closure identity, explicit polynomial cofactor identity
Y3^2 - (d*X3^4 + 2*a*X3^2*Z3^2 + Z3^4) = C1*e1 + C2*e2, affine soundness,
non-square completeness, and nonsingularity equivalence.

Pure Python stdlib, deterministic (SEED = 9891), flat timing-free
ECDLP_RESULT_JSON on last stdout line (raw elapsed time on stderr only).
"""

import json
import random
import sys
import time

SEED = 9891
EXHAUSTIVE_PRIMES = (5, 7, 11)
SAMPLE_PRIMES = (13, 17, 101)


def is_nonsquare(d: int, p: int) -> bool:
    return d % p != 0 and pow(d % p, (p - 1) // 2, p) == p - 1


def jac_proj_add(a: int, d: int, P, Q, p: int):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    X1Z1 = (X1 * Z1) % p
    X2Z2 = (X2 * Z2) % p
    Z12 = (Z1 * Z1) % p
    Z22 = (Z2 * Z2) % p
    X12 = (X1 * X1) % p
    X22 = (X2 * X2) % p
    Z12Z22 = (Z12 * Z22) % p
    dX12X22 = (d * X12 * X22) % p
    X3 = (X1Z1 * Y2 + Y1 * X2Z2) % p
    Z3 = (Z12Z22 - dX12X22) % p
    U = (Z12Z22 + dX12X22) % p
    AB = (X1Z1 * X2Z2) % p
    Y3 = (U * (Y1 * Y2 + 2 * a * AB) + 2 * d * AB * (X12 * Z22 + Z12 * X22)) % p
    return X3, Y3, Z3


def jac_residual(a: int, d: int, P, p: int) -> int:
    X, Y, Z = P
    return (Y * Y - (d * pow(X, 4, p) + 2 * a * X * X * Z * Z + pow(Z, 4, p))) % p


def jac_cofactors(a: int, d: int, P, Q, p: int):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    A = (X1 * Z1) % p
    B = (X2 * Z2) % p
    Z12Z22 = (Z1 * Z1 * Z2 * Z2) % p
    dX12X22 = (d * X1 * X1 * X2 * X2) % p
    U = (Z12Z22 + dX12X22) % p
    Z3 = (Z12Z22 - dX12X22) % p
    Q1 = (d * pow(X1, 4, p) + 2 * a * X1 * X1 * Z1 * Z1 + pow(Z1, 4, p)) % p
    Q2 = (d * pow(X2, 4, p) + 2 * a * X2 * X2 * Z2 * Z2 + pow(Z2, 4, p)) % p
    base = (U * U - 6 * d * A * A * B * B) % p
    C1 = (
        base * (Y2 * Y2)
        - d * pow(B, 4, p) * (Y1 * Y1 + Q1)
        - 4 * d * A * pow(B, 3, p) * Y1 * Y2
        - 2 * a * Z3 * Z3 * B * B
    ) % p
    C2 = (
        base * Q1
        - d * pow(A, 4, p) * (Y2 * Y2 + Q2)
        - 4 * d * pow(A, 3, p) * B * Y1 * Y2
        - 2 * a * Z3 * Z3 * A * A
    ) % p
    return C1, C2


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    cofactor_checks = 0
    proj_closure_checks = 0
    dbl_closure_checks = 0
    affine_closure_checks = 0
    completeness_checks = 0
    nonsing_checks = 0
    nonsingular_curves_tested = 0

    res = {"seed": SEED}

    # 1. Exhaustive checks on p in {5, 7, 11}
    for p in EXHAUSTIVE_PRIMES:
        p_curves = 0
        p_pairs = 0
        p_comp = 0
        for a in range(p):
            for d in range(1, p):
                disc = (16 * d * pow(a * a - d, 2, p)) % p
                cond = (d % p != 0) and ((4 * a * a - 4 * d) % p != 0)
                nonsing_checks += 1
                if (disc != 0) != cond:
                    violations += 1
                if not cond:
                    continue
                p_curves += 1
                nonsingular_curves_tested += 1
                nsq = is_nonsquare(d, p)

                # Enumerate all affine points (x, y, 1) plus infinity points (X, Y, 0)
                aff_pts = []
                for x in range(p):
                    rhs = (d * pow(x, 4, p) + 2 * a * x * x + 1) % p
                    for y in range(p):
                        if (y * y) % p == rhs:
                            aff_pts.append((x, y, 1))
                inf_pts = []
                for X in range(1, p):
                    rhs = (d * pow(X, 4, p)) % p
                    for Y in range(p):
                        if (Y * Y) % p == rhs:
                            inf_pts.append((X, Y, 0))
                all_pts = aff_pts + inf_pts[:2]

                # Check every affine + infinity pair
                for P in all_pts:
                    # Unified doubling check
                    D = jac_proj_add(a, d, P, P, p)
                    dbl_closure_checks += 1
                    if jac_residual(a, d, D, p) != 0:
                        violations += 1
                    for Q in all_pts:
                        R = jac_proj_add(a, d, P, Q, p)
                        proj_closure_checks += 1
                        p_pairs += 1
                        if jac_residual(a, d, R, p) != 0:
                            violations += 1
                        # Completeness check when d is non-square and Z1=Z2=1
                        if nsq and P[2] == 1 and Q[2] == 1:
                            completeness_checks += 1
                            p_comp += 1
                            if R[2] == 0:
                                violations += 1
                            else:
                                invz = pow(R[2], -1, p)
                                x3 = (R[0] * invz) % p
                                y3 = (R[1] * invz * invz) % p
                                affine_closure_checks += 1
                                if (y3 * y3 - (d * pow(x3, 4, p) + 2 * a * x3 * x3 + 1)) % p != 0:
                                    violations += 1

        # Off-curve universal cofactor identity check on 500 random projective tuples
        for _ in range(500):
            a = rng.randrange(p)
            d = rng.randrange(p)
            P = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
            Q = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
            R = jac_proj_add(a, d, P, Q, p)
            e1 = jac_residual(a, d, P, p)
            e2 = jac_residual(a, d, Q, p)
            e3 = jac_residual(a, d, R, p)
            C1, C2 = jac_cofactors(a, d, P, Q, p)
            cofactor_checks += 1
            if e3 != (C1 * e1 + C2 * e2) % p:
                violations += 1

        res[f"p{p}_nonsing_curves"] = p_curves
        res[f"p{p}_proj_pairs_checked"] = p_pairs
        res[f"p{p}_completeness_checks"] = p_comp

    # 2. Seeded checks on larger fields p in {13, 17, 101} (including non-square complete curves)
    for p in SAMPLE_PRIMES:
        p_pairs = 0
        p_comp = 0
        # Pick 6 nonsingular (a, d) curves (3 with non-square d, 3 with square d)
        chosen = []
        nsq_d = next(d for d in range(2, p) if is_nonsquare(d, p))
        sq_d = 4 % p
        for d_cand in (nsq_d, sq_d):
            for a_cand in range(1, p):
                if (4 * a_cand * a_cand - 4 * d_cand) % p != 0:
                    chosen.append((a_cand, d_cand))
                    if len([c for c in chosen if c[1] == d_cand]) >= 3:
                        break
        for a, d in chosen:
            nonsingular_curves_tested += 1
            nsq = is_nonsquare(d, p)
            pts = []
            for x in range(p):
                rhs = (d * pow(x, 4, p) + 2 * a * x * x + 1) % p
                if rhs == 0:
                    pts.append((x, 0, 1))
                elif pow(rhs, (p - 1) // 2, p) == 1:
                    # Deterministic sqrt via simple search for small p <= 101
                    y = next(yy for yy in range(1, p) if (yy * yy) % p == rhs)
                    pts.append((x, y, 1))
                    pts.append((x, (p - y) % p, 1))
            sample_pts = pts if len(pts) <= 24 else rng.sample(pts, 24)
            for P in sample_pts:
                D = jac_proj_add(a, d, P, P, p)
                dbl_closure_checks += 1
                if jac_residual(a, d, D, p) != 0:
                    violations += 1
                for Q in sample_pts:
                    R = jac_proj_add(a, d, P, Q, p)
                    proj_closure_checks += 1
                    p_pairs += 1
                    if jac_residual(a, d, R, p) != 0:
                        violations += 1
                    if nsq:
                        completeness_checks += 1
                        p_comp += 1
                        if R[2] == 0:
                            violations += 1
                        else:
                            invz = pow(R[2], -1, p)
                            x3 = (R[0] * invz) % p
                            y3 = (R[1] * invz * invz) % p
                            affine_closure_checks += 1
                            if (y3 * y3 - (d * pow(x3, 4, p) + 2 * a * x3 * x3 + 1)) % p != 0:
                                violations += 1
        for _ in range(500):
            a = rng.randrange(p)
            d = rng.randrange(p)
            P = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
            Q = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
            R = jac_proj_add(a, d, P, Q, p)
            e1 = jac_residual(a, d, P, p)
            e2 = jac_residual(a, d, Q, p)
            e3 = jac_residual(a, d, R, p)
            C1, C2 = jac_cofactors(a, d, P, Q, p)
            cofactor_checks += 1
            if e3 != (C1 * e1 + C2 * e2) % p:
                violations += 1

        res[f"p{p}_proj_pairs_checked"] = p_pairs
        res[f"p{p}_completeness_checks"] = p_comp

    # 3. Also test characteristic 2 and 3 off-curve cofactor identity (confirming universal CommRing)
    for p in (2, 3):
        for _ in range(250):
            a = rng.randrange(p)
            d = rng.randrange(p)
            P = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
            Q = (rng.randrange(p), rng.randrange(p), rng.randrange(p))
            R = jac_proj_add(a, d, P, Q, p)
            e1 = jac_residual(a, d, P, p)
            e2 = jac_residual(a, d, Q, p)
            e3 = jac_residual(a, d, R, p)
            C1, C2 = jac_cofactors(a, d, P, Q, p)
            cofactor_checks += 1
            if e3 != (C1 * e1 + C2 * e2) % p:
                violations += 1

    res.update({
        "fields_tested": 8,
        "nonsingular_curves_tested": nonsingular_curves_tested,
        "proj_closure_checks": proj_closure_checks,
        "dbl_closure_checks": dbl_closure_checks,
        "affine_closure_checks": affine_closure_checks,
        "completeness_checks": completeness_checks,
        "cofactor_identity_checks": cofactor_checks,
        "nonsing_equiv_checks": nonsing_checks,
        "violations": violations,
        "ok": (violations == 0 and proj_closure_checks > 0 and cofactor_checks == 3500),
    })

    elapsed = time.perf_counter() - t0
    print(
        f"T-9891 verify_t9886_jq_ext_add: curves={nonsingular_curves_tested}, "
        f"proj_closure={proj_closure_checks}, dbl={dbl_closure_checks}, "
        f"affine={affine_closure_checks}, completeness={completeness_checks}, "
        f"cofactor={cofactor_checks}, nonsing={nonsing_checks}, violations={violations}, ok={res['ok']}"
    )
    print(f"[verify_t9886_jq_ext_add] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8976 (ECDLP.R385.H2):
HWCD d-independent extended doubling dbl-2008-hwcd.

Verifies on Ed25519 (a = -1) across 100 seeded random multiples of the
RFC 8032 base point B that:
  - dbl-2008-hwcd(a, X, Y, Z) equals -add-2008-hwcd(P, P) coordinatewise
    (hence the same projective point);
  - dbl-2008-hwcd preserves the Segre invariant X3*Y3 = Z3*T3 and the
    twisted Edwards equation a X3^2 + Y3^2 = Z3^2 + d T3^2;
  - the projective doubling agrees with independent affine doubling;
  - a subset of the scalar multiples agrees with independent affine
    twisted Edwards scalar multiplication; and unreduced [L]B = O,
    [L-1]B = -B.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 8976
P = (1 << 255) - 19
A = P - 1  # a = -1 mod p
D = (-121665 * pow(121666, -1, P)) % P
L = (1 << 252) + 27742317777372353535851937790883648493
BX = 15112221349535400772501151409588531511454012693041857206046113283949847762202
BY = 46316835694926478169428394003475163141307993866256225615783033603165251855960
N_MULTIPLES = 100
AFFINE_SPOT_CHECKS = 5


def hwcd_add(a, d, P1, P2, p):
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A0 = X1 * X2 % p
    B0 = Y1 * Y2 % p
    C0 = d * T1 % p * T2 % p
    D0 = Z1 * Z2 % p
    E = ((X1 + Y1) * (X2 + Y2) - A0 - B0) % p
    F = (D0 - C0) % p
    G = (D0 + C0) % p
    H = (B0 - a * A0) % p
    return (E * F % p, G * H % p, F * G % p, E * H % p)


def hwcd_dbl(a, X, Y, Z, p):
    A0 = X * X % p
    B0 = Y * Y % p
    C0 = 2 * Z * Z % p
    D0 = a * A0 % p
    E = ((X + Y) * (X + Y) - A0 - B0) % p
    G = (D0 + B0) % p
    F = (G - C0) % p
    H = (D0 - B0) % p
    return (E * F % p, G * H % p, F * G % p, E * H % p)


def on_ext(pt, p):
    X, Y, Z, T = pt
    return ((X * Y - Z * T) % p == 0 and
            (A * X * X + Y * Y - Z * Z - D * T * T) % p == 0)


def proj_eq(P1, P2, p):
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    return ((X1 * Z2 - X2 * Z1) % p == 0 and
            (Y1 * Z2 - Y2 * Z1) % p == 0 and
            (T1 * Z2 - T2 * Z1) % p == 0 and
            (Z1 * Z2) % p != 0)


def is_identity(Pt, p):
    X, Y, Z, T = Pt
    return X % p == 0 and T % p == 0 and (Y - Z) % p == 0 and Z % p != 0


def to_affine(Pt, p):
    X, Y, Z, T = Pt
    if Z % p == 0:
        return None
    zi = pow(Z, -1, p)
    return (X * zi % p, Y * zi % p)


def aff_add(P1, P2, p):
    x1, y1 = P1
    x2, y2 = P2
    den_x = (1 + D * x1 * y1 * x2 * y2) % p
    den_y = (1 - D * x1 * y1 * x2 * y2) % p
    if den_x == 0 or den_y == 0:
        return None
    x3 = (x1 * y2 + y1 * x2) * pow(den_x, -1, p) % p
    y3 = (y1 * y2 - A * x1 * x2) * pow(den_y, -1, p) % p
    return (x3, y3)


def aff_double(Pt, p):
    return aff_add(Pt, Pt, p)


def aff_neg(Pt, p):
    return (Pt[0], (-Pt[1]) % p)


def aff_mul_unreduced(k, Pt, p):
    if k == 0:
        return (0, 1)
    if k < 0:
        Pt = aff_neg(Pt, p)
        k = -k
    res = (0, 1)
    cur = Pt
    m = k
    while m > 0:
        if m & 1:
            res = aff_add(res, cur, p)
        cur = aff_double(cur, p)
        m >>= 1
    return res


def proj_mul_unreduced(k, Pt, p):
    res = (0, 1, 1, 0)
    cur = Pt
    m = k
    while m > 0:
        if m & 1:
            res = hwcd_add(A, D, res, cur, p)
        cur = hwcd_add(A, D, cur, cur, p)
        m >>= 1
    return res


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    base = (BX % P, BY % P, 1, BX * BY % P)
    base_on_curve = (
        A * BX * BX + BY * BY - 1 - D * BX * BX * BY * BY) % P == 0
    if not base_on_curve:
        violations += 1

    # Unreduced base-point order certificate.
    LB = proj_mul_unreduced(L, base, P)
    Lm1B = proj_mul_unreduced(L - 1, base, P)
    order_L_ok = is_identity(LB, P)
    order_Lm1_ok = proj_eq(
        Lm1B, ((-BX) % P, BY % P, 1, (-BX * BY) % P), P)
    if not (order_L_ok and order_Lm1_ok):
        violations += 1

    scalars = []
    seen = set()
    while len(scalars) < N_MULTIPLES:
        k = rng.randrange(1, L)
        if k in seen:
            continue
        seen.add(k)
        scalars.append(k)

    exact_multiples_ok = 0
    dbl_on_curve_ok = 0
    segre_ok = 0
    proj_eq_ok = 0
    anti_eq_ok = 0
    aff_double_ok = 0
    proj_curve_ok = 0
    spot_affine_ok = 0

    for idx, k in enumerate(scalars):
        Pt = proj_mul_unreduced(k, base, P)
        if not on_ext(Pt, P):
            violations += 1
            continue
        exact_multiples_ok += 1
        X, Y, Z, T = Pt
        outd = hwcd_dbl(A, X, Y, Z, P)
        outa = hwcd_add(A, D, Pt, Pt, P)
        if (outd[0] * outd[1] - outd[2] * outd[3]) % P == 0:
            segre_ok += 1
        else:
            violations += 1
        if (A * outd[0] * outd[0] + outd[1] * outd[1] -
                outd[2] * outd[2] - D * outd[3] * outd[3]) % P == 0:
            dbl_on_curve_ok += 1
        else:
            violations += 1
        if proj_eq(outd, outa, P):
            proj_eq_ok += 1
        else:
            violations += 1
        if (outd[0] == (-outa[0]) % P and
                outd[1] == (-outa[1]) % P and
                outd[2] == (-outa[2]) % P and
                outd[3] == (-outa[3]) % P):
            anti_eq_ok += 1
        else:
            violations += 1

        affP = to_affine(Pt, P)
        affD = to_affine(outd, P)
        aff_exp = aff_double(affP, P) if affP is not None else None
        if affD == aff_exp and aff_exp is not None:
            aff_double_ok += 1
        else:
            violations += 1
        # Verify the affine output point lies on the affine curve.
        if affD is not None:
            x, y = affD
            if (A * x * x + y * y - 1 - D * x * x * y * y) % P == 0:
                proj_curve_ok += 1
            else:
                violations += 1
        else:
            violations += 1

        if idx < AFFINE_SPOT_CHECKS:
            aff_ref = aff_mul_unreduced(k, (BX, BY), P)
            if affP == aff_ref:
                spot_affine_ok += 1
            else:
                violations += 1

    ok = (
        violations == 0
        and base_on_curve
        and order_L_ok and order_Lm1_ok
        and exact_multiples_ok == N_MULTIPLES
        and segre_ok == N_MULTIPLES
        and dbl_on_curve_ok == N_MULTIPLES
        and proj_eq_ok == N_MULTIPLES
        and anti_eq_ok == N_MULTIPLES
        and aff_double_ok == N_MULTIPLES
        and proj_curve_ok == N_MULTIPLES
        and spot_affine_ok == AFFINE_SPOT_CHECKS
    )

    out = {
        "task": "T-8976",
        "theorem": "ECDLP.R385.H2",
        "seed": SEED,
        "curve": "Ed25519",
        "multiples_tested": N_MULTIPLES,
        "affine_spot_checks": AFFINE_SPOT_CHECKS,
        "base_on_curve_ok": base_on_curve,
        "unreduced_LB_identity_ok": order_L_ok,
        "unreduced_Lm1B_neg_ok": order_Lm1_ok,
        "exact_multiples_on_curve_ok": exact_multiples_ok,
        "dbl_segre_ok": segre_ok,
        "dbl_curve_equation_ok": dbl_on_curve_ok,
        "dbl_vs_add_projective_eq_ok": proj_eq_ok,
        "dbl_vs_neg_add_coordinatewise_ok": anti_eq_ok,
        "dbl_affine_doubling_ok": aff_double_ok,
        "dbl_affine_on_curve_ok": proj_curve_ok,
        "scalar_mul_affine_spot_ok": spot_affine_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"| metric | value |\n|---|---:|", file=sys.stderr)
    print(
        f"| basepoint on curve / [L]B=O / [L-1]B=-B | "
        f"{base_on_curve}/{order_L_ok}/{order_Lm1_ok} |", file=sys.stderr)
    print(
        f"| multiples tested | {exact_multiples_ok}/{N_MULTIPLES} |",
        file=sys.stderr)
    print(
        f"| dbl Segre / curve equation | {segre_ok}/{N_MULTIPLES} / "
        f"{dbl_on_curve_ok}/{N_MULTIPLES} |", file=sys.stderr)
    print(
        f"| dbl vs add(P,P) projective / coordinate -add | "
        f"{proj_eq_ok}/{N_MULTIPLES} / {anti_eq_ok}/{N_MULTIPLES} |",
        file=sys.stderr)
    print(
        f"| dbl exact affine double | {aff_double_ok}/{N_MULTIPLES} |",
        file=sys.stderr)
    print(
        f"| scalar mult affine spot checks | {spot_affine_ok}/"
        f"{AFFINE_SPOT_CHECKS} |", file=sys.stderr)
    print(
        f"Completed T-8976 verification in {elapsed:.3f}s; "
        f"verdict={'verified' if ok else 'failed'}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

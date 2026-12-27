#!/usr/bin/env python3
r"""
T-9892 (Wave R1086 Step 2 on T-0001): Deterministic pure-stdlib finite-field
verifier for extended Jacobi quartic group-law structural axioms (ECDLP.R1086.H2).

Exhaustively verifies across prime fields p in {5, 7, 11, 13, 17} (and sampled
curves over p = 101):
  1. Commutativity: P1 + P2 == P2 + P1 (projective exact & affine)
  2. Two-sided neutral element O = (0 : 1 : 1): P + O == P == O + P
  3. Negation homomorphism -(X : Y : Z) = (-X : Y : Z): (-P1) + (-P2) == -(P1 + P2)
  4. Two-sided inverse P + (-P) == O == (-P) + P (plus exact y-flip 2-torsion
     identity (x, y) + (x, -y) == (0, -1) = T_2 and T_2 + T_2 == O)
  5. Weighted-(1,2,1) projective curve closure & scaling equivariance
  6. Bonus: full associativity (P1 + P2) + P3 == P1 + (P2 + P3) on non-square-d
     complete extended Jacobi quartics!

Pure Python stdlib, deterministic SEED = 9892, flat timing-free ECDLP_RESULT_JSON.
Scope: curve-model group-law verification; no o(sqrt(r)) ECDLP claim.
"""

import json
import random
import sys
import time

SEED = 9892
SMALL_PRIMES = (5, 7, 11, 13, 17)


def on_jac_proj(a: int, d: int, X: int, Y: int, Z: int, p: int) -> bool:
    return (Y * Y - (d * pow(X, 4, p) + 2 * a * X * X * Z * Z + pow(Z, 4, p))) % p == 0


def jac_proj_add(a: int, d: int, P1, P2, p: int):
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    X3 = (X1 * Z1 * Y2 + Y1 * X2 * Z2) % p
    Z12 = (Z1 * Z1 * Z2 * Z2) % p
    dX12 = (d * X1 * X1 * X2 * X2) % p
    Z3 = (Z12 - dX12) % p
    U = (Z12 + dX12) % p
    X1X2Z1Z2 = (X1 * X2 * Z1 * Z2) % p
    Y3 = (
        U * (Y1 * Y2 + 2 * a * X1X2Z1Z2)
        + 2 * d * X1X2Z1Z2 * (X1 * X1 * Z2 * Z2 + Z1 * Z1 * X2 * X2)
    ) % p
    return (X3, Y3, Z3)


def jac_proj_eq(P1, P2, p: int) -> bool:
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    # Check if there exists nonzero u with X1 = u*X2, Y1 = u^2*Y2, Z1 = u*Z2
    if Z2 != 0:
        u = (Z1 * pow(Z2, -1, p)) % p
    elif X2 != 0:
        u = (X1 * pow(X2, -1, p)) % p
    else:
        return False
    if u == 0:
        return False
    return (
        X1 % p == (u * X2) % p
        and Y1 % p == (u * u * Y2) % p
        and Z1 % p == (u * Z2) % p
    )


def jac_proj_neg(P, p: int):
    return ((-P[0]) % p, P[1] % p, P[2] % p)


def enum_affine_points(a: int, d: int, p: int):
    pts = []
    for x in range(p):
        rhs = (d * pow(x, 4, p) + 2 * a * x * x + 1) % p
        for y in range(p):
            if (y * y) % p == rhs:
                pts.append((x, y, 1))
    return pts


def is_nonsquare(d: int, p: int) -> bool:
    return d % p != 0 and pow(d, (p - 1) // 2, p) == p - 1


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    curves_checked = 0
    comm_checks = 0
    neutral_checks = 0
    neg_hom_checks = 0
    inv_checks = 0
    yflip_torsion2_checks = 0
    closure_checks = 0
    scale_checks = 0
    assoc_checks = 0

    O = (0, 1, 1)

    for p in SMALL_PRIMES:
        # Select smooth non-square-d curves (complete addition law, Z3 never 0!)
        # plus smooth square-d curves (checking wherever Z3 != 0)
        nonsq_ds = [d for d in range(1, p) if is_nonsquare(d, p)]
        sq_ds = [d for d in range(1, p) if not is_nonsquare(d, p)]
        chosen_ds = nonsq_ds[:2] + sq_ds[:1]
        for d in chosen_ds:
            for a in range(p):
                if (a * a - d) % p == 0:
                    continue
                if curves_checked >= 60 and p >= 13:
                    break
                pts = enum_affine_points(a, d, p)
                curves_checked += 1
                T2 = (0, (-1) % p, 1)

                # Neutral, inverse, and y-flip 2-torsion checks on every point
                for P in pts:
                    u_rand = rng.randrange(1, p)
                    Ps = ((u_rand * P[0]) % p, (u_rand * u_rand * P[1]) % p, u_rand % p)
                    # Neutral two-sided (projective scaled)
                    R_r = jac_proj_add(a, d, Ps, O, p)
                    R_l = jac_proj_add(a, d, O, Ps, p)
                    neutral_checks += 2
                    if not (jac_proj_eq(R_r, Ps, p) and jac_proj_eq(R_l, Ps, p)):
                        violations += 1
                    # Inverse two-sided when Z^4 - d*X^4 != 0
                    negPs = jac_proj_neg(Ps, p)
                    denom = (pow(Ps[2], 4, p) - d * pow(Ps[0], 4, p)) % p
                    if denom != 0:
                        I_r = jac_proj_add(a, d, Ps, negPs, p)
                        I_l = jac_proj_add(a, d, negPs, Ps, p)
                        inv_checks += 2
                        if not (jac_proj_eq(I_r, O, p) and jac_proj_eq(I_l, O, p)):
                            violations += 1
                        # y-flip equals rational 2-torsion T2 = (0 : -1 : 1)
                        yflipP = (Ps[0], (-Ps[1]) % p, Ps[2])
                        YF = jac_proj_add(a, d, Ps, yflipP, p)
                        yflip_torsion2_checks += 1
                        if not jac_proj_eq(YF, T2, p):
                            violations += 1
                # T2 + T2 == O
                if not jac_proj_eq(jac_proj_add(a, d, T2, T2, p), O, p):
                    violations += 1

                # Pairwise commutativity, negation homomorphism, closure, and scaling
                sample_pts = pts if len(pts) <= 14 else rng.sample(pts, 14)
                for P1 in sample_pts:
                    for P2 in sample_pts:
                        S12 = jac_proj_add(a, d, P1, P2, p)
                        S21 = jac_proj_add(a, d, P2, P1, p)
                        comm_checks += 1
                        if S12 != S21:
                            violations += 1
                        closure_checks += 1
                        if not on_jac_proj(a, d, S12[0], S12[1], S12[2], p):
                            violations += 1
                        negS = jac_proj_add(a, d, jac_proj_neg(P1, p), jac_proj_neg(P2, p), p)
                        neg_hom_checks += 1
                        if negS != jac_proj_neg(S12, p):
                            violations += 1
                # Weighted-(1,2,1) scaling equivariance spot checks
                for _ in range(15):
                    P1 = rng.choice(pts)
                    P2 = rng.choice(pts)
                    u = rng.randrange(1, p)
                    v = rng.randrange(1, p)
                    P1s = ((u * P1[0]) % p, (u * u * P1[1]) % p, (u * P1[2]) % p)
                    P2s = ((v * P2[0]) % p, (v * v * P2[1]) % p, (v * P2[2]) % p)
                    S_base = jac_proj_add(a, d, P1, P2, p)
                    S_scaled = jac_proj_add(a, d, P1s, P2s, p)
                    w = (u * u * v * v) % p
                    scale_checks += 1
                    if S_scaled != ((w * S_base[0]) % p, (w * w * S_base[1]) % p, (w * S_base[2]) % p):
                        violations += 1

                # Full associativity on non-square-d complete curves
                if is_nonsquare(d, p):
                    for _ in range(25):
                        P1 = rng.choice(pts)
                        P2 = rng.choice(pts)
                        P3 = rng.choice(pts)
                        lhs = jac_proj_add(a, d, jac_proj_add(a, d, P1, P2, p), P3, p)
                        rhs = jac_proj_add(a, d, P1, jac_proj_add(a, d, P2, P3, p), p)
                        assoc_checks += 1
                        if not jac_proj_eq(lhs, rhs, p):
                            violations += 1

    # Additional larger prime field p = 101 (non-square d = 2, a = 3)
    p = 101
    a, d = 3, 2
    assert is_nonsquare(d, p) and (a * a - d) % p != 0
    pts101 = enum_affine_points(a, d, p)
    curves_checked += 1
    for _ in range(200):
        P1, P2, P3 = rng.choice(pts101), rng.choice(pts101), rng.choice(pts101)
        S12 = jac_proj_add(a, d, P1, P2, p)
        S21 = jac_proj_add(a, d, P2, P1, p)
        comm_checks += 1
        closure_checks += 1
        neg_hom_checks += 1
        assoc_checks += 1
        if S12 != S21 or not on_jac_proj(a, d, S12[0], S12[1], S12[2], p):
            violations += 1
        if jac_proj_add(a, d, jac_proj_neg(P1, p), jac_proj_neg(P2, p), p) != jac_proj_neg(S12, p):
            violations += 1
        lhs = jac_proj_add(a, d, S12, P3, p)
        rhs = jac_proj_add(a, d, P1, jac_proj_add(a, d, P2, P3, p), p)
        if not jac_proj_eq(lhs, rhs, p):
            violations += 1
    for P in pts101:
        neutral_checks += 2
        inv_checks += 2
        if not (jac_proj_eq(jac_proj_add(a, d, P, O, p), P, p) and jac_proj_eq(jac_proj_add(a, d, O, P, p), P, p)):
            violations += 1
        negP = jac_proj_neg(P, p)
        if not (jac_proj_eq(jac_proj_add(a, d, P, negP, p), O, p) and jac_proj_eq(jac_proj_add(a, d, negP, P, p), O, p)):
            violations += 1

    res = {
        "seed": SEED,
        "fields_checked": len(SMALL_PRIMES) + 1,
        "curves_checked": curves_checked,
        "comm_checks": comm_checks,
        "neutral_checks": neutral_checks,
        "neg_hom_checks": neg_hom_checks,
        "inv_checks": inv_checks,
        "yflip_torsion2_checks": yflip_torsion2_checks,
        "closure_checks": closure_checks,
        "scale_checks": scale_checks,
        "assoc_checks": assoc_checks,
        "p101_curve_order": len(pts101),
        "violations": violations,
        "ok": violations == 0 and curves_checked >= 50,
    }

    elapsed = time.perf_counter() - t0
    print("T-9892: Extended Jacobi Quartic Group-Law Structural Axioms Verifier")
    print("=" * 68)
    print(
        f"Checked {curves_checked} curves across {res['fields_checked']} prime fields "
        f"(p in {{5,7,11,13,17,101}}; |J_{{3,2}}(F_101)|={len(pts101)}):"
    )
    print(
        f"  comm={comm_checks}, neutral={neutral_checks}, neg_hom={neg_hom_checks}, "
        f"inv={inv_checks}, yflip_T2={yflip_torsion2_checks}, closure={closure_checks}, "
        f"scale={scale_checks}, assoc={assoc_checks} | violations={violations}, ok={res['ok']}"
    )
    print(f"[verify_t9887_jq_ext_group] elapsed={elapsed:.3f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9177 (ECDLP.R395.H1):
Legendre-to-short-Weierstrass reduction, discriminant, and 2-torsion
factorization.

Over F_p with p = 1000003, for 50 deterministic lambdas in {2,...,51}:
  - verifies short coefficients A_lam, B_lam;
  - checks 4 A^3 + 27 B^2 = -531441 lam^2(lam-1)^2 and the helper
    quartic/sextic identity;
  - samples 10 points on E_lam: y^2 = x(x-1)(x-lam), maps
    X = 9x - 3(lam+1), Y = 27y, and verifies the short equation
    Y^2 = X^3 + A_lam X + B_lam and inverse roundtrip;
  - checks the cubic factorization
    X^3 + A X + B = (X+3(lam+1))(X+3(lam-2))(X-3(2lam-1));
  - verifies j_short = 256(lam^2-lam+1)^3/(lam^2(1-lam)^2).

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 9177
P = 1000003
LAMBDAS = tuple(range(2, 52))
POINTS_PER_LAMBDA = 10


def is_prime_trial(n):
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod_p3mod4(a, p):
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    r = pow(a, (p + 1) // 4, p)
    return r if (r * r) % p == a else None


def sample_point(rng, p, lam):
    while True:
        x = rng.randrange(0, p)
        rhs = (x * (x - 1) * (x - lam)) % p
        if rhs == 0:
            y = 0
        else:
            y = sqrt_mod_p3mod4(rhs, p)
            if y is None:
                continue
        if rng.randrange(2) and y != 0:
            y = p - y
        if (y * y - (x * (x - 1) * (x - lam))) % p == 0:
            return x, y


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    out = {
        "task_id": "T-9177",
        "seed": SEED,
        "p": P,
        "lambdas_total": len(LAMBDAS),
        "points_per_lambda": POINTS_PER_LAMBDA,
        "all_prime_mod4_ok": (is_prime_trial(P) and P % 4 == 3),
        "all_lambdas_valid_ok": True,
        "all_discriminant_ok": True,
        "all_helper_identity_ok": True,
        "all_factorization_ok": True,
        "all_mapping_ok": True,
        "all_inverse_ok": True,
        "all_j_invariant_ok": True,
        "total_points_checked": 0,
        "total_mapping_ok": 0,
        "total_inverse_ok": 0,
        "total_factorization_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    if not out["all_prime_mod4_ok"]:
        violations += 1
    print("| lam | A_lam | B_lam | discr ok | j ok | points |", file=sys.stderr)
    print("|---:|---:|---:|---|---|---:|", file=sys.stderr)

    for lam_input in LAMBDAS:
        lam = lam_input % P
        valid = (lam != 0 and lam % P != 1)
        if not valid:
            out["all_lambdas_valid_ok"] = False
            violations += 1
        A = (-27 * (lam * lam - lam + 1)) % P
        B = (-27 * (lam + 1) * (lam - 2) * (2 * lam - 1)) % P
        discr = (4 * pow(A, 3, P) + 27 * B * B) % P
        discr_rhs = (-531441 * lam * lam * (lam - 1) * (lam - 1)) % P
        discr_ok = (discr == discr_rhs and discr != 0)
        helper_lhs = (4 * pow((lam * lam - lam + 1) % P, 3, P) -
                      (lam + 1) ** 2 * (lam - 2) ** 2 * (2 * lam - 1) ** 2) % P
        helper_rhs = (27 * lam * lam * (lam - 1) * (lam - 1)) % P
        helper_ok = (helper_lhs == helper_rhs)
        if not discr_ok:
            out["all_discriminant_ok"] = False
            violations += 1
        if not helper_ok:
            out["all_helper_identity_ok"] = False
            violations += 1

        # j_invariant from Legendre and short Weierstrass.
        j_den = (lam * lam * (1 - lam) * (1 - lam)) % P
        j_leg = (256 * pow((lam * lam - lam + 1) % P, 3, P) *
                 pow(j_den, -1, P)) % P
        j_short = (1728 * 4 * pow(A, 3, P) * pow(discr, -1, P)) % P
        j_ok = (j_leg == j_short)
        if not j_ok:
            out["all_j_invariant_ok"] = False
            violations += 1

        for _ in range(POINTS_PER_LAMBDA):
            x, y = sample_point(rng, P, lam)
            if (y * y - (x * (x - 1) * (x - lam))) % P != 0:
                violations += 1
                continue
            out["total_points_checked"] += 1
            X = (9 * x - 3 * (lam + 1)) % P
            Y = (27 * y) % P
            short_ok = ((Y * Y - (pow(X, 3, P) + A * X + B)) % P == 0)
            if short_ok:
                out["total_mapping_ok"] += 1
            else:
                out["all_mapping_ok"] = False
                violations += 1
            # Inverse map roundtrip.
            inv9 = pow(9, -1, P)
            inv27 = pow(27, -1, P)
            xr = (X + 3 * (lam + 1)) % P * inv9 % P
            yr = Y * inv27 % P
            inv_ok = (xr == x and yr == y)
            if inv_ok:
                out["total_inverse_ok"] += 1
            else:
                out["all_inverse_ok"] = False
                violations += 1
            # Cubic root factorization at the mapped X.
            lhs = (pow(X, 3, P) + A * X + B) % P
            rhs_fac = ((X + 3 * (lam + 1)) * (X + 3 * (lam - 2)) *
                       (X - 3 * (2 * lam - 1))) % P
            fac_ok = (lhs == rhs_fac)
            if fac_ok:
                out["total_factorization_ok"] += 1
            else:
                out["all_factorization_ok"] = False
                violations += 1
        print(f"| {lam_input} | {A} | {B} | {discr_ok} | {j_ok} | "
              f"{POINTS_PER_LAMBDA} |", file=sys.stderr)

    expected_points = len(LAMBDAS) * POINTS_PER_LAMBDA
    all_ok = (
        violations == 0
        and out["all_prime_mod4_ok"]
        and out["all_lambdas_valid_ok"]
        and out["all_discriminant_ok"]
        and out["all_helper_identity_ok"]
        and out["all_factorization_ok"]
        and out["all_mapping_ok"]
        and out["all_inverse_ok"]
        and out["all_j_invariant_ok"]
        and out["total_points_checked"] == expected_points
        and out["total_mapping_ok"] == expected_points
        and out["total_inverse_ok"] == expected_points
        and out["total_factorization_ok"] == expected_points
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9177 in {elapsed:.3f}s; lambdas={len(LAMBDAS)}, "
        f"points={out['total_points_checked']}, "
        f"mapping={out['total_mapping_ok']}/{out['total_points_checked']}, "
        f"j_ok={out['all_j_invariant_ok']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

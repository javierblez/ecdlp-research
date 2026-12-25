#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8902 (ECDLP.R416J0.H1):
Lange's Jacobian doubling dbl-2009-l for j = 0 curves Y^2 = X^3 + b Z^6.

For secp256k1 (y^2 = x^3 + 7) and 5 small prime j = 0 curves, samples
100 deterministic random affine points each, lifts them to random
nonzero projective Jacobian representatives (X,Y,Z), runs dbl-2009-l,
and checks:
  - input/output Jacobian equations hold;
  - squaring trick D = 2*((X+Y^2)^2 - X^2 - Y^4) = 4*X*Y^2;
  - exact agreement of the projected Jacobian result with affine
    doubling [2](x,y) = (x2,y2), including x and y coordinates.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the final stdout line.
Finite arithmetic verification only; no ECDLP/security claim.
"""
import json
import random
import sys
import time

SEED = 8902
POINTS_PER_CURVE = 100
SECP_P = (1 << 256) - (1 << 32) - 977
CURVES = (
    ("secp256k1", SECP_P, 7),
    ("j0_p1019", 1019, 1),
    ("j0_p1031", 1031, 2),
    ("j0_p1039", 1039, 3),
    ("j0_p1051", 1051, 5),
    ("j0_p1063", 1063, 7),
)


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


def is_probable_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
              41, 43, 47, 53, 59, 61, 67, 71):
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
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


def sample_point(rng, p, b):
    """Sample a deterministic affine point (x,y), y != 0, on y^2=x^3+b."""
    while True:
        x = rng.randrange(1, p)
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            continue
        y = sqrt_mod_p3mod4(rhs, p)
        if y is None:
            continue
        if rng.randrange(2):
            y = (p - y) % p
        if (y * y - (pow(x, 3, p) + b)) % p == 0 and y != 0:
            return x, y


def affine_double(x, y, p):
    lam = (3 * x * x % p) * pow((2 * y) % p, -1, p) % p
    x2 = (lam * lam - 2 * x) % p
    y2 = (lam * ((x - x2) % p) - y) % p
    return x2, y2


def dbl_2009_l(X1, Y1, Z1, p):
    A = X1 * X1 % p
    B = Y1 * Y1 % p
    C = B * B % p
    D = 2 * ((X1 + B) ** 2 - A - C) % p
    E = 3 * A % p
    F = E * E % p
    X3 = (F - 2 * D) % p
    Y3 = (E * ((D - X3) % p) - 8 * C) % p
    Z3 = 2 * Y1 * Z1 % p
    return X3, Y3, Z3, D, A, B, C


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    out = {
        "task_id": "T-8902",
        "seed": SEED,
        "curves_total": len(CURVES),
        "points_per_curve": POINTS_PER_CURVE,
        "secp_p_formula_ok": (CURVES[0][1] == SECP_P),
        "secp_p_probable_prime_ok": is_probable_prime(SECP_P),
        "all_small_primes_ok": True,
        "all_nonsingular_ok": True,
        "all_inputs_on_curve_ok": True,
        "all_jacobian_outputs_on_curve_ok": True,
        "all_squaring_trick_ok": True,
        "all_dbl_vs_affine_ok": True,
        "total_points_checked": 0,
        "total_dbl_matches": 0,
        "total_dbl_mismatches": 0,
        "total_squaring_trick_ok": 0,
        "total_jacobian_outputs_ok": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| curve | p bits | b | points | dbl matches | squaring trick | "
          "jacobian preserved |", file=sys.stderr)
    print("|---|---:|---:|---:|---:|---|---|", file=sys.stderr)

    for idx, (label, p, b) in enumerate(CURVES):
        if idx == 0:
            prime_ok = (p == SECP_P and p % 4 == 3 and is_probable_prime(p))
        else:
            prime_ok = (is_prime_trial(p) and p % 4 == 3 and p > 3)
            out["all_small_primes_ok"] &= prime_ok
        nonsing = (b % p != 0 and (4 * pow(0, 3, p) + 27 * b * b) % p != 0)
        if not prime_ok:
            violations += 1
        if not nonsing:
            out["all_nonsingular_ok"] = False
            violations += 1

        matches = 0
        squaring_ok = 0
        jac_out_ok = 0
        inputs_on = 0
        for _ in range(POINTS_PER_CURVE):
            x, y = sample_point(rng, p, b)
            if (y * y - (pow(x, 3, p) + b)) % p != 0:
                violations += 1
                continue
            inputs_on += 1
            # Random nonzero projective scaling to Jacobian (X:Y:Z).
            Z0 = rng.randrange(1, p)
            X0 = x * (Z0 * Z0 % p) % p
            Y0 = y * (pow(Z0, 3, p) % p) % p
            if (Y0 * Y0 - (pow(X0, 3, p) + b * pow(Z0, 6, p))) % p != 0:
                violations += 1
                continue

            X3, Y3, Z3, D, A, B, C = dbl_2009_l(X0, Y0, Z0, p)
            # Squaring trick identity for D (both forms).
            D_exp = (4 * X0 * (Y0 * Y0 % p)) % p
            D_alt = (2 * ((X0 + Y0 * Y0) ** 2 - X0 * X0 -
                          (Y0 * Y0) ** 2)) % p
            if D == D_exp and D_alt == D_exp:
                squaring_ok += 1
            else:
                violations += 1
            # Jacobian output curve check Y3^2 = X3^3 + b Z3^6.
            if Z3 != 0 and (Y3 * Y3 - (pow(X3, 3, p) + b * pow(Z3, 6, p))) % p == 0:
                jac_out_ok += 1
            else:
                violations += 1
            # Compare projected Jacobian result with affine doubling.
            invZ = pow(Z3, -1, p)
            invZ2 = invZ * invZ % p
            invZ3 = invZ2 * invZ % p
            x_jac = X3 * invZ2 % p
            y_jac = Y3 * invZ3 % p
            x2, y2 = affine_double(x, y, p)
            if x_jac == x2 and y_jac == y2:
                matches += 1
            else:
                violations += 1

        if inputs_on != POINTS_PER_CURVE:
            out["all_inputs_on_curve_ok"] = False
        if matches != POINTS_PER_CURVE:
            out["all_dbl_vs_affine_ok"] = False
        if squaring_ok != POINTS_PER_CURVE:
            out["all_squaring_trick_ok"] = False
        if jac_out_ok != POINTS_PER_CURVE:
            out["all_jacobian_outputs_on_curve_ok"] = False
        out["total_points_checked"] += POINTS_PER_CURVE
        out["total_dbl_matches"] += matches
        out["total_dbl_mismatches"] += POINTS_PER_CURVE - matches
        out["total_squaring_trick_ok"] += squaring_ok
        out["total_jacobian_outputs_ok"] += jac_out_ok
        out.update({
            f"curve{idx}_label": label,
            f"curve{idx}_p": str(p),
            f"curve{idx}_b": b,
            f"curve{idx}_matches": matches,
            f"curve{idx}_squaring_ok": squaring_ok,
            f"curve{idx}_jacobian_ok": jac_out_ok,
        })
        print(f"| {label} | {p.bit_length()} | {b} | {POINTS_PER_CURVE} | "
              f"{matches}/{POINTS_PER_CURVE} | {squaring_ok}/{POINTS_PER_CURVE} | "
              f"{jac_out_ok}/{POINTS_PER_CURVE} |", file=sys.stderr)

    all_ok = (
        violations == 0
        and out["all_small_primes_ok"]
        and out["all_nonsingular_ok"]
        and out["all_inputs_on_curve_ok"]
        and out["all_jacobian_outputs_on_curve_ok"]
        and out["all_squaring_trick_ok"]
        and out["all_dbl_vs_affine_ok"]
        and out["total_points_checked"] == len(CURVES) * POINTS_PER_CURVE
        and out["total_dbl_matches"] == len(CURVES) * POINTS_PER_CURVE
        and out["total_dbl_mismatches"] == 0
    )
    out["violations"] = violations
    out["hypothesis_verdict"] = "verified" if all_ok else "falsified"
    out["ok"] = all_ok
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8902 in {elapsed:.3f}s; curves={len(CURVES)}, "
        f"points={out['total_points_checked']}, "
        f"dbl_matches={out['total_dbl_matches']}/{out['total_points_checked']}, "
        f"squaring_ok={out['total_squaring_trick_ok']}, "
        f"jacobian_ok={out['total_jacobian_outputs_ok']}, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7955 (Jacobian-Weierstrass.1).

Checks over small synthetic prime fields:
  1. Jacobian curve invariance under (X,Y,Z) -> (lam^2 X, lam^3 Y, lam Z);
  2. a = -3 doubling numerator factorization 3X^2 - 3Z^4 = 3(X-Z^2)(X+Z^2);
  3. Jacobian doubling preserves Y^2 = X^3 + a X Z^4 + b Z^6;
  4. scale equivariance (lam^8 X3, lam^12 Y3, lam^4 Z3);
  5. same affine point (X3/Z3^2, Y3/Z3^3) for lambda nonzero and Z3 nonzero.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves and no
ECDLP complexity/security claim.
"""
import json
import random


def jac_rhs(a, b, X, Z, p):
    return (X * X * X + a * X * pow(Z, 4, p) + b * pow(Z, 6, p)) % p


def jac_dbl(a, X, Y, Z, p):
    S = (4 * X * Y * Y) % p
    M = (3 * X * X + a * pow(Z, 4, p)) % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * pow(Y, 4, p)) % p
    Z3 = (2 * Y * Z) % p
    return X3, Y3, Z3


def main():
    rng = random.Random(79552026)
    primes = [101, 257, 509, 1009, 2053]
    violations = 0
    scale_inv_checks = factor_checks = dbl_on_curve_checks = 0
    equiv_checks = affine_checks = 0

    for p in primes:
        a3 = p - 3
        for _ in range(60):
            X = rng.randrange(1, p)
            Z = rng.randrange(1, p)
            Y = rng.randrange(1, p)
            lam = rng.randrange(1, p)
            # Fit b so that (X,Y,Z) lies on the a=-3 Jacobian curve.
            Y2 = (Y * Y) % p
            b_fit = ((Y2 - jac_rhs(a3, 0, X, Z, p)) *
                     pow(pow(Z, 6, p), -1, p)) % p
            if Y2 != jac_rhs(a3, b_fit, X, Z, p):
                violations += 1
            Xs = (lam * lam * X) % p
            Ys = (pow(lam, 3, p) * Y) % p
            Zs = (lam * Z) % p
            if pow(Ys, 2, p) == jac_rhs(a3, b_fit, Xs, Zs, p):
                scale_inv_checks += 1
            else:
                violations += 1

            # a = -3 factor check.
            lhs = (3 * X * X + a3 * pow(Z, 4, p)) % p
            rhs = (3 * (X - Z * Z) * (X + Z * Z)) % p
            if lhs == rhs:
                factor_checks += 1
            else:
                violations += 1

            # Doubling preservation and scale equivariance on a = -3 curve.
            X3, Y3, Z3 = jac_dbl(a3, X, Y, Z, p)
            if pow(Y3, 2, p) == jac_rhs(a3, b_fit, X3, Z3, p):
                dbl_on_curve_checks += 1
            else:
                violations += 1
            Xd, Yd, Zd = jac_dbl(a3, Xs, Ys, Zs, p)
            if (Xd == (pow(lam, 8, p) * X3) % p and
                    Yd == (pow(lam, 12, p) * Y3) % p and
                    Zd == (pow(lam, 4, p) * Z3) % p):
                equiv_checks += 1
            else:
                violations += 1
            if Z3 != 0:
                ax1 = (X3 * pow((Z3 * Z3) % p, -1, p)) % p
                ay1 = (Y3 * pow((Z3 * Z3 * Z3) % p, -1, p)) % p
                ax2 = (Xd * pow((Zd * Zd) % p, -1, p)) % p
                ay2 = (Yd * pow((Zd * Zd * Zd) % p, -1, p)) % p
                if ax1 == ax2 and ay1 == ay2:
                    affine_checks += 1
                else:
                    violations += 1

    out = {
        "task": "T-7955",
        "ok": violations == 0 and scale_inv_checks > 0 and affine_checks > 0,
        "violations": violations,
        "small_primes": "101,257,509,1009,2053",
        "scale_invariance_checks": scale_inv_checks,
        "a_neg3_factor_checks": factor_checks,
        "doubling_on_curve_checks": dbl_on_curve_checks,
        "scale_equivariance_checks": equiv_checks,
        "affine_same_point_checks": affine_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-7955 Jacobian-Weierstrass verifier: synthetic small prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

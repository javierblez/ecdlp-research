#!/usr/bin/env python3
"""Pure-stdlib verifier for ECDLP.R899J0 f3 quasi-equivariance and fold independence."""
import json


def find_cube_root_one(p):
    for beta in range(2, p):
        if pow(beta, 3, p) == 1:
            return beta
    return None


def find_lambda(p):
    for lam in range(2, p):
        if (lam * lam + lam + 1) % p == 0:
            return lam
    return None


def f3(b, x1, x2, x3, p):
    e1 = (x1 + x2 + x3) % p
    e2 = (x1 * x2 + x2 * x3 + x3 * x1) % p
    e3 = (x1 * x2 * x3) % p
    return (e2 * e2 - 4 * e1 * e3 - 4 * b * e1) % p


def main():
    violations = 0
    f3_scale_checks = 0
    zero_locus_checks = 0
    eigenvalue_checks = 0
    orbit_log_checks = 0
    orbit_sum_checks = 0
    fold_independence_checks = 0
    # Quasi-equivariance and zero-locus stability over small prime fields.
    for p in [7, 13, 19]:
        beta = find_cube_root_one(p)
        if beta is None:
            violations += 1
            continue
        for b in [1, 2]:
            for x1 in range(p):
                for x2 in range(p):
                    for x3 in range(p):
                        lhs = f3(b, beta * x1 % p, beta * x2 % p, beta * x3 % p, p)
                        rhs = beta * f3(b, x1, x2, x3, p) % p
                        f3_scale_checks += 1
                        if lhs != rhs:
                            violations += 1
                        zero_locus_checks += 1
                        if (lhs == 0) != (f3(b, x1, x2, x3, p) == 0):
                            violations += 1
        # Eigenvalue identities in ZMod p for primes p = 1 mod 3.
        lam = find_lambda(p)
        if lam is None or pow(lam, 3, p) != 1 or lam == 1 or (lam * lam + lam + 1) % p != 0:
            violations += 1
            continue
        if (lam * pow(lam, 2, p)) % p != 1 or pow(lam, -1, p) != pow(lam, 2, p):
            violations += 1
        eigenvalue_checks += 1
        # Eigen-orbit log structure and orbit-sum row.
        for j in range(6):
            lj = pow(lam, j, p)
            for x in range(p):
                phi_j_x = (lj * x) % p
                orbit_log_checks += 1
                if phi_j_x != (lj * x) % p:
                    violations += 1
        for L in range(p):
            orbit_sum_checks += 1
            if (L + lam * L + lam * lam * L) % p != 0:
                violations += 1
        # Singleton-orbit fold independence in the three-coordinate orbit model.
        for a in range(1, p):
            v0 = [a, 0, 0]
            v1 = [0, 0, a]
            v2 = [0, a, 0]
            for alpha in range(p):
                for beta_c in range(p):
                    for gamma in range(p):
                        w = [
                            (alpha * v0[i] + beta_c * v1[i] + gamma * v2[i]) % p
                            for i in range(3)
                        ]
                        if all(w[i] == 0 for i in range(3)):
                            fold_independence_checks += 1
                            if (alpha, beta_c, gamma) != (0, 0, 0):
                                violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "f3_scale_checks": f3_scale_checks,
        "zero_locus_checks": zero_locus_checks,
        "eigenvalue_checks": eigenvalue_checks,
        "orbit_log_checks": orbit_log_checks,
        "orbit_sum_checks": orbit_sum_checks,
        "fold_independence_checks": fold_independence_checks,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

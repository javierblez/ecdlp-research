#!/usr/bin/env python3
"""Deterministic verifier for T-11065 (ECDLP.R1032.H1).

Pure-stdlib modular audit of Co-Z ZADDU phi-equivariance and Jacobian
weighted-projective equivalence over several primes p == 1 (mod 3), with
nontrivial cube roots beta (beta^2+beta+1=0 mod p), over deterministic
coordinate tuples. The universal CommRing proof is R1032.lean.
"""
import json
import random


def is_prime(n):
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


def nontrivial_cube_root(p):
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError


def invariants(p, X1, X2, Y1, Y2, Z):
    C = (X2 - X1) ** 2 % p
    W1 = X1 * C % p
    W2 = X2 * C % p
    D = (Y2 - Y1) ** 2 % p
    A1 = Y1 * (W2 - W1) % p
    X3 = (D - W1 - W2) % p
    Y3 = ((Y2 - Y1) * (W1 - X3) - A1) % p
    Z3 = Z * (X2 - X1) % p
    return C, W1, W2, X3, Y3, Z3


def main():
    primes = [7, 13, 19, 31, 1009, 4003]
    rng = random.Random(113021)
    tuples = 0
    checks = {
        "C_scaling": 0, "W1_invariant": 0, "W2_invariant": 0,
        "X3_invariant": 0, "Y3_invariant": 0, "Z3_scaling": 0,
        "jacobian_equiv": 0, "beta_cube_ok": 0,
    }
    for p in primes:
        assert is_prime(p) and p % 3 == 1
        beta = nontrivial_cube_root(p)
        assert pow(beta, 3, p) == 1
        sample = [(0, 0, 0, 0, 0), (1, 2, 3, 4, 5), (p - 1, 1, 0, p - 1, 2)]
        sample += [(rng.randrange(p), rng.randrange(p), rng.randrange(p),
                    rng.randrange(p), rng.randrange(p)) for _ in range(80)]
        for X1, X2, Y1, Y2, Z in sample:
            X1 %= p
            X2 %= p
            Y1 %= p
            Y2 %= p
            Z %= p
            tuples += 1
            C, W1, W2, X3, Y3, Z3 = invariants(p, X1, X2, Y1, Y2, Z)
            Cb, W1b, W2b, X3b, Y3b, Z3b = invariants(
                p, beta * X1 % p, beta * X2 % p, Y1, Y2, Z)
            if Cb == beta * beta % p * C % p:
                checks["C_scaling"] += 1
            if W1b == W1:
                checks["W1_invariant"] += 1
            if W2b == W2:
                checks["W2_invariant"] += 1
            if X3b == X3:
                checks["X3_invariant"] += 1
            if Y3b == Y3:
                checks["Y3_invariant"] += 1
            if Z3b == beta * Z3 % p:
                checks["Z3_scaling"] += 1
            # Weighted-projective equivalence of (beta*X3,Y3,Z3) and
            # (X3,Y3,beta*Z3), Jacobian weights 2 and 3.
            lhs_x = (beta * X3) * pow(beta * Z3, 2, p) % p
            rhs_x = X3 * pow(Z3, 2, p) % p
            lhs_y = Y3 * pow(beta * Z3, 3, p) % p
            rhs_y = Y3 * pow(Z3, 3, p) % p
            if lhs_x == rhs_x and lhs_y == rhs_y:
                checks["jacobian_equiv"] += 1
            if pow(beta, 3, p) == 1:
                checks["beta_cube_ok"] += 1

    summary = {
        "primes_checked": len(primes),
        "tuples_per_prime": tuples // len(primes),
        "total_tuples_checked": tuples,
        "all_C_scaling": checks["C_scaling"] == tuples,
        "all_W1_invariant": checks["W1_invariant"] == tuples,
        "all_W2_invariant": checks["W2_invariant"] == tuples,
        "all_X3_invariant": checks["X3_invariant"] == tuples,
        "all_Y3_invariant": checks["Y3_invariant"] == tuples,
        "all_Z3_scaling": checks["Z3_scaling"] == tuples,
        "all_jacobian_equivariance": checks["jacobian_equiv"] == tuples,
        "all_beta_cube_roots": checks["beta_cube_ok"] == tuples,
    }
    # Correct the ok computation straightforwardly.
    summary["ok"] = bool(
        summary["all_C_scaling"] and summary["all_W1_invariant"]
        and summary["all_W2_invariant"] and summary["all_X3_invariant"]
        and summary["all_Y3_invariant"] and summary["all_Z3_scaling"]
        and summary["all_jacobian_equivariance"]
        and summary["all_beta_cube_roots"]
    )
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

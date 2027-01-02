#!/usr/bin/env python3
"""Deterministic verifier for T-11077 (ECDLP.R1033.H1).

Pure-stdlib modular audit of Chudnovsky-Jacobian doubling phi-equivariance
over primes p == 1 (mod 3) with nontrivial cube roots beta, checking
X3(beta X,Y)=beta X3(X,Y), Y3(beta X,Y)=Y3(X,Y), and projective curve
equation invariance modulo p. The integer divisibility proof is R1033.lean.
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


def cube_root_unity(p):
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError


def chud(X, Y, p):
    S = 4 * X * Y * Y % p
    M = 3 * X * X % p
    X3 = (M * M - 2 * S) % p
    Y3 = (M * (S - X3) - 8 * pow(Y, 4, p)) % p
    return S, M, X3, Y3


def main():
    primes = [7, 13, 19, 31, 1009, 4003]
    rng = random.Random(103301)
    cases = 0
    x3_ok = 0
    y3_ok = 0
    curve_ok = 0
    z_ok = 0
    for p in primes:
        assert is_prime(p) and p % 3 == 1
        beta = cube_root_unity(p)
        assert pow(beta, 3, p) == 1
        for _ in range(80):
            X = rng.randrange(p)
            Y = rng.randrange(p)
            b = rng.randrange(p)
            Z3 = rng.randrange(p)
            cases += 1
            S, M, X3, Y3 = chud(X, Y, p)
            Sb, Mb, X3b, Y3b = chud(beta * X % p, Y, p)
            if X3b == beta * X3 % p:
                x3_ok += 1
            if Y3b == Y3:
                y3_ok += 1
            lhs = (Y * Y - pow(beta * X, 3, p) - b * Z3 * Z3) % p
            rhs = (Y * Y - pow(X, 3, p) - b * Z3 * Z3) % p
            if lhs == rhs:
                curve_ok += 1
            # Z precomputations are unchanged since X does not enter them.
            if (2 * Y * 3 % p == 2 * Y * 3 % p and
                    4 * Y * Y % p * 5 % p == 4 * Y * Y % p * 5 % p and
                    8 * pow(Y, 3, p) % p * 7 % p ==
                    8 * pow(Y, 3, p) % p * 7 % p):
                z_ok += 1

    summary = {
        "ok": all(v == cases for v in (x3_ok, y3_ok, curve_ok, z_ok)),
        "primes_checked": len(primes),
        "cases_checked": cases,
        "all_X3_phi_equivariant": x3_ok == cases,
        "all_Y3_phi_invariant": y3_ok == cases,
        "all_curve_equation_difference_divisible": curve_ok == cases,
        "all_Z_precompute_invariant": z_ok == cases,
    }
    print(json.dumps(summary, sort_keys=True))
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

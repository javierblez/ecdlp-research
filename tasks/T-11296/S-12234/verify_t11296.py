#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11296 (ECDLP.R1150.H1).

Checks OMDL blinded-challenge algebraic recovery modulo r:
  hblind:  r | (n' - (alpha*n + beta))
  horacle: r | (n_hat' - n')
  hinv:    r | (alpha*alpha_inv - 1)
implies
  r | ((n_hat' - beta) - alpha*n)
  r | ((n_hat' - beta)*alpha_inv - n).
Flat timing-free scalar JSON on final stdout line.
"""
import json
import math
import random

SEED = 115001
POS = (1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23)
NEG = (-2, -3, -4, -5, -7, -8, -9, -11, -13)


def divides(r, x):
    return x == 0 if r == 0 else x % r == 0


def inv_mod(a, m):
    if m == 1:
        return 0
    if math.gcd(a % m, m) != 1:
        return None
    return pow(a % m, -1, m)


def check(r, n, np, nhat, alpha, beta, ainv):
    if not (divides(r, np - (alpha * n + beta))
            and divides(r, nhat - np)
            and divides(r, alpha * ainv - 1)):
        return None
    c1 = divides(r, (nhat - beta) - alpha * n)
    c2 = divides(r, (nhat - beta) * ainv - n)
    return bool(c1 and c2)


def main():
    out = {
        "task": "T-11296",
        "seed": SEED,
        "grid_cases_checked": 0,
        "grid_cases_passed": 0,
        "negative_modulus_cases_checked": 0,
        "negative_modulus_cases_passed": 0,
        "zero_modulus_cases_checked": 0,
        "zero_modulus_cases_passed": 0,
        "random_cases_checked": 0,
        "random_cases_passed": 0,
        "random_composite_moduli_cases": 0,
        "identity_checks": 0,
        "identity_failures": 0,
        "violations": 0,
    }
    for r in POS + NEG:
        m = abs(r)
        for alpha in range(1, 6):
            ainv = inv_mod(alpha, m)
            if ainv is None:
                continue
            for beta in (-1, 0, 1, 2):
                for n in (-2, -1, 0, 1, 2):
                    for q1, q2 in ((0, 0), (1, -1), (-1, 1)):
                        np = alpha * n + beta + r * q1
                        nhat = np + r * q2
                        res = check(r, n, np, nhat, alpha, beta, ainv)
                        if res is None:
                            out["violations"] += 1
                            continue
                        out["grid_cases_checked"] += 1
                        if r < 0:
                            out["negative_modulus_cases_checked"] += 1
                        if res:
                            out["grid_cases_passed"] += 1
                            if r < 0:
                                out["negative_modulus_cases_passed"] += 1
                        else:
                            out["violations"] += 1
    for alpha in (-1, 1):
        ainv = alpha
        for beta in (-1, 0, 1):
            for n in (-2, 0, 2):
                np = alpha * n + beta
                nhat = np
                res = check(0, n, np, nhat, alpha, beta, ainv)
                if res is None:
                    out["violations"] += 1
                else:
                    out["zero_modulus_cases_checked"] += 1
                    if res:
                        out["zero_modulus_cases_passed"] += 1
                    else:
                        out["violations"] += 1
    out["identity_checks"] += 4
    for (n, np, nhat, alpha, beta, ainv) in (
            (5, 7, 11, 3, 4, 5), (-8, 9, -12, 7, -3, 11)):
        if (nhat - beta) - alpha * n != (nhat - np) + (np - (alpha * n + beta)):
            out["identity_failures"] += 1
        if (nhat - beta) * ainv - n != (
                ((nhat - beta) - alpha * n) * ainv +
                (alpha * ainv - 1) * n):
            out["identity_failures"] += 1
    rng = random.Random(SEED)
    mods = [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 29, 31,
            37, 41, 43, 47, 97, 101, 1009, 9973,
            -2, -3, -4, -5, -7, -8, -9, -11, -13, -17, -19, -101]
    for _ in range(5000):
        r = rng.choice(mods)
        m = abs(r)
        alpha = rng.randint(-100, 100)
        ainv = inv_mod(alpha, m)
        if ainv is None:
            continue
        beta = rng.randint(-100, 100)
        n = rng.randint(-1000, 1000)
        q1 = rng.randint(-20, 20)
        q2 = rng.randint(-20, 20)
        np = alpha * n + beta + r * q1
        nhat = np + r * q2
        res = check(r, n, np, nhat, alpha, beta, ainv)
        if res is None:
            out["violations"] += 1
            continue
        out["random_cases_checked"] += 1
        if res:
            out["random_cases_passed"] += 1
        else:
            out["violations"] += 1
        if m > 1 and m not in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
                               31, 37, 41, 43, 47, 97, 101, 1009, 9973):
            out["random_composite_moduli_cases"] += 1
    out["ok"] = bool(
        out["violations"] == 0
        and out["identity_failures"] == 0
        and out["grid_cases_checked"] > 0
        and out["grid_cases_passed"] == out["grid_cases_checked"]
        and out["negative_modulus_cases_checked"] > 0
        and out["negative_modulus_cases_passed"] ==
            out["negative_modulus_cases_checked"]
        and out["zero_modulus_cases_checked"] > 0
        and out["zero_modulus_cases_passed"] ==
            out["zero_modulus_cases_checked"]
        and out["random_cases_checked"] > 0
        and out["random_cases_passed"] == out["random_cases_checked"]
        and out["random_composite_moduli_cases"] > 0
        and out["identity_checks"] == 4)
    print("T-11296 R1150.H1 OMDL blinded-challenge recovery verifier")
    print(f"grid={out['grid_cases_passed']}/{out['grid_cases_checked']} "
          f"neg={out['negative_modulus_cases_passed']}/"
          f"{out['negative_modulus_cases_checked']} "
          f"zero={out['zero_modulus_cases_passed']}/"
          f"{out['zero_modulus_cases_checked']} "
          f"random={out['random_cases_passed']}/{out['random_cases_checked']} "
          f"composite={out['random_composite_moduli_cases']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

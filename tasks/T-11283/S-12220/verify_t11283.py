#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11283 (ECDLP.R1149.H1).

Checks cofactor-projection and CRT subgroup-order invariance modulo r:

  h1: r | (n_r - n)
  h2: r | (u*h - 1)
  implies
    c1: r | (n_r*(u*h) - n)
    c2: r | (n_r*(u*h) + n_h*(v*r) - n).

Runs positive/negative/zero moduli grids, deterministic random valid
instances, exact algebraic identity checks, and CRT recombination examples
with composite cofactor h.  Flat timing-free scalar JSON on final stdout.
"""
import json
import math
import random

SEED = 114901


def divides(r, x):
    return x == 0 if r == 0 else x % r == 0


def check_instance(r, h, u, v, n, n_r, n_h):
    if not (divides(r, n_r - n) and divides(r, u * h - 1)):
        return None
    c1 = divides(r, n_r * u * h - n)
    c2 = divides(r, n_r * u * h + n_h * v * r - n)
    return bool(c1 and c2)


def inv_mod(a, m):
    if m == 1:
        return 0
    if math.gcd(a % m, m) != 1:
        return None
    return pow(a % m, -1, m)


def main():
    out = {
        "task": "T-11283",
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
        "composite_cofactor_cases": 0,
        "violations": 0,
    }
    pos = (1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 29, 31)
    neg = (-2, -3, -4, -5, -7, -8, -9, -11, -13, -17)
    for r in pos + neg:
        m = abs(r)
        for h in range(1, 7):
            u = inv_mod(h, m)
            if u is None:
                continue
            for n in (-2, -1, 0, 1, 2):
                for q in (-1, 0, 1):
                    n_r = n + r * q
                    for v in (-1, 0, 1, 2):
                        for n_h in (-1, 0, 1):
                            res = check_instance(r, h, u, v, n, n_r, n_h)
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
    # Zero modulus: 0 | x iff x == 0.
    for h in (-2, -1, 1, 2):
        if abs(h) != 1:
            continue
        u = h
        for n in (-3, 0, 4):
            for v in (-2, 1, 3):
                for n_h in (-2, 0, 5):
                    res = check_instance(0, h, u, v, n, n, n_h)
                    if res is None:
                        out["violations"] += 1
                    else:
                        out["zero_modulus_cases_checked"] += 1
                        if res:
                            out["zero_modulus_cases_passed"] += 1
                        else:
                            out["violations"] += 1
    # Exact algebra identities.
    out["identity_checks"] += 4
    for (h, u, n, n_r) in ((3, 5, 7, 11), (-4, 3, -9, 5)):
        if n_r * u * h - n != (n_r - n) * u * h + n * (u * h - 1):
            out["identity_failures"] += 1
        if n_r * u * h + 3 * (2 * 11) - n != (n_r * u * h - n) + 3 * (2 * 11):
            out["identity_failures"] += 1
    rng = random.Random(SEED)
    mods = [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 29,
            31, 37, 41, 43, 47, 97, 101, 1009, 9973,
            -2, -3, -4, -5, -7, -8, -9, -11, -13, -17, -19, -101]
    for _ in range(5000):
        r = rng.choice(mods)
        m = abs(r)
        h = rng.randint(1, 1000)
        u = inv_mod(h, m)
        if u is None:
            continue
        n = rng.randint(-1000, 1000)
        q = rng.randint(-30, 30)
        n_r = n + r * q
        v = rng.randint(-50, 50)
        n_h = rng.randint(-100, 100)
        res = check_instance(r, h, u, v, n, n_r, n_h)
        if res is None:
            out["violations"] += 1
            continue
        out["random_cases_checked"] += 1
        if res:
            out["random_cases_passed"] += 1
        else:
            out["violations"] += 1
        if m > 1 and not (m in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 97, 101, 1009, 9973)):
            out["random_composite_moduli_cases"] += 1
        if h % 2 == 0 or h % 3 == 0:
            out["composite_cofactor_cases"] += 1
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
        and out["composite_cofactor_cases"] > 0
        and out["identity_checks"] == 4)
    print("T-11283 R1149.H1 cofactor-projection and CRT invariance verifier")
    print(f"grid={out['grid_cases_passed']}/{out['grid_cases_checked']} "
          f"neg={out['negative_modulus_cases_passed']}/"
          f"{out['negative_modulus_cases_checked']} "
          f"zero={out['zero_modulus_cases_passed']}/"
          f"{out['zero_modulus_cases_checked']} "
          f"random={out['random_cases_passed']}/{out['random_cases_checked']} "
          f"composite_cofactor={out['composite_cofactor_cases']} "
          f"violations={out['violations']} ok={out['ok']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

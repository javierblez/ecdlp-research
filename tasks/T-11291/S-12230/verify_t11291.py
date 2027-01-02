#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11291 (ECDLP.R1041.H1).

Checks G6-equivariant Okamoto witness-collision extraction modulo r:

  hrel:   r | ((ds1 + ds2*n) - de*(x1 + x2*n))
  hde:    r | (de*dinv - 1)
  hdelta: r | ((ds2*dinv - x2)*delta_inv - 1)

  implies
    c1: r | ((ds1*dinv - x1) + (ds2*dinv - x2)*n)
    c2: r | ((ds1*dinv - x1)*delta_inv + n).

Covers positive/negative/zero moduli grids, deterministic random valid
instances, exact identity checks, and composite moduli.  Flat timing-free
scalar JSON on the final stdout line.
"""
import json
import math
import random

SEED = 104101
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


def check(r, ds1, ds2, n, de, dinv, x1, x2, di):
    if not (divides(r, (ds1 + ds2 * n) - de * (x1 + x2 * n))
            and divides(r, de * dinv - 1)
            and divides(r, (ds2 * dinv - x2) * di - 1)):
        return None
    c1 = divides(r, (ds1 * dinv - x1) + (ds2 * dinv - x2) * n)
    c2 = divides(r, (ds1 * dinv - x1) * di + n)
    return bool(c1 and c2)


def main():
    out = {
        "task": "T-11291",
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
    # Deterministic grid with constructed valid instances.
    for r in POS + NEG:
        m = abs(r)
        for de in range(1, 5):
            dinv = inv_mod(de, m)
            if dinv is None:
                continue
            for ds2 in (-1, 0, 1, 2):
                for x2 in (-1, 0, 1, 2):
                    b = (ds2 * dinv - x2) % m
                    di = inv_mod(b, m)
                    if di is None:
                        continue
                    for n in (-1, 0, 1, 2):
                        for x1 in (-1, 0, 1):
                            for q in (-1, 0, 1):
                                base = de * (x1 + x2 * n) - ds2 * n
                                ds1 = base + r * q
                                res = check(r, ds1, ds2, n, de,
                                            dinv, x1, x2, di)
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
    # Zero-modulus exact equality cases (r = 0: |x| iff x==0).
    for de in (-1, 1):
        dinv = de
        for ds2 in (-1, 0, 1):
            for x2 in (-1, 0, 1):
                b = ds2 * dinv - x2
                if abs(b) != 1:
                    continue
                di = b
                for n in (-2, 0, 2):
                    for x1 in (-1, 0, 1):
                        ds1 = de * (x1 + x2 * n) - ds2 * n
                        res = check(0, ds1, ds2, n, de, dinv, x1, x2, di)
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
    for (ds1, ds2, n, de, dinv, x1, x2, di) in (
            (7, 3, 5, 11, 13, 17, 19, 23),
            (-9, 4, -6, 15, 7, -11, 13, -5)):
        lhs = (ds1 + ds2 * n) - de * (x1 + x2 * n)
        if (ds1 * dinv - x1) + (ds2 * dinv - x2) * n != (
                lhs * dinv + (de * dinv - 1) * (x1 + x2 * n)):
            out["identity_failures"] += 1
        A = ds1 * dinv - x1
        B = ds2 * dinv - x2
        if A * di + n != (A + B * n) * di - (B * di - 1) * n:
            out["identity_failures"] += 1
    # Deterministic random valid instances.
    rng = random.Random(SEED)
    mods = [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 29, 31,
            37, 41, 43, 47, 53, 59, 61, 97, 101, 1009, 9973,
            -2, -3, -4, -5, -7, -8, -9, -11, -13, -17, -19, -23, -101]
    for _ in range(5000):
        r = rng.choice(mods)
        m = abs(r)
        de = rng.randint(-50, 50)
        dinv = inv_mod(de, m)
        if dinv is None:
            continue
        ds2 = rng.randint(-50, 50)
        x2 = rng.randint(-50, 50)
        b = (ds2 * dinv - x2) % m
        di = inv_mod(b, m)
        if di is None:
            continue
        n = rng.randint(-100, 100)
        x1 = rng.randint(-100, 100)
        q = rng.randint(-20, 20)
        ds1 = de * (x1 + x2 * n) - ds2 * n + r * q
        res = check(r, ds1, ds2, n, de, dinv, x1, x2, di)
        if res is None:
            out["violations"] += 1
            continue
        out["random_cases_checked"] += 1
        if res:
            out["random_cases_passed"] += 1
        else:
            out["violations"] += 1
        if m > 1 and m not in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
                               31, 37, 41, 43, 47, 53, 59, 61, 97, 101,
                               1009, 9973):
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
    print("T-11291 R1041.H1 G6-equivariant Okamoto witness extraction verifier")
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

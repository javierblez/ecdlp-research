#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11314 (ECDLP.R1152.H1).

Checks distinguished-point collision extraction modulo r:
  hcol: r | ((a1+a2? no) (a1+b1*n)-(a2+b2*n))
  hinv: r | ((b2-b1)*Delta_inv - 1)
implies r | ((a1-a2)*Delta_inv - n).
Flat timing-free scalar JSON on final stdout line.
"""
import json
import math
import random

SEED = 115201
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


def check(r, a1, b1, a2, b2, n, di):
    if not (divides(r, (a1 + b1 * n) - (a2 + b2 * n))
            and divides(r, (b2 - b1) * di - 1)):
        return None
    return bool(divides(r, (a1 - a2) * di - n))


def main():
    out = {
        "task": "T-11314",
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
        for db in (-2, -1, 1, 2):
            di = inv_mod(db, m)
            if di is None:
                continue
            for a2 in (-1, 0, 1):
                for b2 in (-1, 0, 1):
                    b1 = b2 - db
                    for n in (-1, 0, 1, 2):
                        for q in (-1, 0, 1):
                            a1 = a2 + db * n + r * q
                            res = check(r, a1, b1, a2, b2, n, di)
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
    for db in (-1, 1):
        di = db
        for a2 in (-1, 0, 1):
            for b2 in (-1, 0, 1):
                b1 = b2 - db
                for n in (-2, 0, 2):
                    a1 = a2 + db * n
                    res = check(0, a1, b1, a2, b2, n, di)
                    if res is None:
                        out["violations"] += 1
                    else:
                        out["zero_modulus_cases_checked"] += 1
                        if res:
                            out["zero_modulus_cases_passed"] += 1
                        else:
                            out["violations"] += 1
    out["identity_checks"] += 4
    for (a1, b1, a2, b2, n, di) in (
            (7, 3, 11, 5, 13, 17), (-9, 4, -3, 7, -5, 11)):
        if (a1 - a2) - (b2 - b1) * n != (a1 + b1 * n) - (a2 + b2 * n):
            out["identity_failures"] += 1
        if (a1 - a2) * di - n != (
                ((a1 - a2) - (b2 - b1) * n) * di +
                ((b2 - b1) * di - 1) * n):
            out["identity_failures"] += 1
    rng = random.Random(SEED)
    mods = [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 29, 31,
            37, 41, 43, 47, 53, 97, 101, 1009, 9973,
            -2, -3, -4, -5, -7, -8, -9, -11, -13, -17, -19, -101]
    for _ in range(5000):
        r = rng.choice(mods)
        m = abs(r)
        db = rng.randint(-100, 100)
        if db == 0:
            db = 1
        di = inv_mod(db, m)
        if di is None:
            continue
        a2 = rng.randint(-1000, 1000)
        b2 = rng.randint(-1000, 1000)
        b1 = b2 - db
        n = rng.randint(-1000, 1000)
        q = rng.randint(-30, 30)
        a1 = a2 + db * n + r * q
        res = check(r, a1, b1, a2, b2, n, di)
        if res is None:
            out["violations"] += 1
            continue
        out["random_cases_checked"] += 1
        if res:
            out["random_cases_passed"] += 1
        else:
            out["violations"] += 1
        if m > 1 and m not in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31,
                               37, 41, 43, 47, 53, 97, 101, 1009, 9973):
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
    print("T-11314 R1152.H1 distinguished-point collision extraction verifier")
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

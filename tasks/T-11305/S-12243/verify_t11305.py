#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11305 (ECDLP.R1151.H1).

Checks Maurer CDH-oracle rational-map evaluation preservation modulo r:
  h_eval:   r | (z - (a*x*y + b*x + c*y + d))
  h_oracle: r | (z_hat - z)
  h_den:    r | (w*w_inv - 1)
implies
  r | (z_hat*w_inv - P*w_inv)
  r | (w*(z_hat*w_inv) - P), P=a*x*y+b*x+c*y+d.
Flat timing-free scalar JSON on final stdout line.
"""
import json
import math
import random

SEED = 115101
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


def check(r, a, b, c, d, x, y, z, zh, w, wi):
    P = a * x * y + b * x + c * y + d
    if not (divides(r, z - P) and divides(r, zh - z)
            and divides(r, w * wi - 1)):
        return None
    c1 = divides(r, zh * wi - P * wi)
    c2 = divides(r, w * (zh * wi) - P)
    return bool(c1 and c2)


def main():
    out = {
        "task": "T-11305",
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
        for w in range(1, 5):
            wi = inv_mod(w, m)
            if wi is None:
                continue
            for a in (-1, 0, 1):
                for b in (0, 1):
                    for c in (0, 1):
                        for d in (-1, 0, 1):
                            for x in (-1, 0, 1):
                                for y in (0, 1):
                                    P = a * x * y + b * x + c * y + d
                                    for zh_off in (-1, 0, 1):
                                        z = P + r * zh_off
                                        for zh_q in (-1, 0, 1):
                                            zh = z + r * zh_q
                                            res = check(r, a, b, c, d,
                                                        x, y, z, zh, w, wi)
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
    for w in (-1, 1):
        wi = w
        for x in (-1, 0, 1):
            for y in (0, 1):
                P = 2 * x * y - x + y + 1
                z = P
                zh = z
                res = check(0, 2, -1, 1, 1, x, y, z, zh, w, wi)
                if res is None:
                    out["violations"] += 1
                else:
                    out["zero_modulus_cases_checked"] += 1
                    if res:
                        out["zero_modulus_cases_passed"] += 1
                    else:
                        out["violations"] += 1
    out["identity_checks"] += 4
    for (a, b, c, d, x, y, z, zh, w, wi) in (
            (2, 3, 5, 7, 11, 13, 17, 19, 23, 29),
            (-1, 2, -3, 4, -5, 6, -7, 8, -9, 11)):
        P = a * x * y + b * x + c * y + d
        if (zh * wi - P * wi) != (zh - P) * wi:
            out["identity_failures"] += 1
        if (w * (zh * wi) - P) != ((w * wi - 1) * zh + (zh - P)):
            out["identity_failures"] += 1
    rng = random.Random(SEED)
    mods = [1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 29, 31,
            37, 41, 43, 47, 53, 97, 101, 1009, 9973,
            -2, -3, -4, -5, -7, -8, -9, -11, -13, -17, -19, -101]
    for _ in range(5000):
        r = rng.choice(mods)
        m = abs(r)
        a, b, c, d = [rng.randint(-20, 20) for _ in range(4)]
        x, y = rng.randint(-20, 20), rng.randint(-20, 20)
        P = a * x * y + b * x + c * y + d
        q1, q2 = rng.randint(-10, 10), rng.randint(-10, 10)
        z = P + r * q1
        zh = z + r * q2
        w = rng.randint(-50, 50)
        wi = inv_mod(w, m)
        if wi is None:
            continue
        res = check(r, a, b, c, d, x, y, z, zh, w, wi)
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
    print("T-11305 R1151.H1 Maurer rational-map evaluation verifier")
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

#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11255 (ECDLP.R1040.H1).

Checks G6-orbit ECDSA nonce-collision extraction modulo r:

  h1: r | (s1*k1 - (z1 + t1*n))
  h2: r | (s2*k2 - (z2 + t2*n))
  h3: r | (k2 - eps*k1)
  h4: r | ((eps*s2*t1 - s1*t2)*dinv - 1)

  implies
    c1: r | ((eps*s2*t1 - s1*t2)*n - (s1*z2 - eps*s2*z1))
    c2: r | ((s1*z2 - eps*s2*z1)*dinv - n).

Covers positive/negative/zero moduli, composite moduli, deterministic random
valid instances, exact algebraic identities, and the six G6 orbit multipliers
{±1, ±lambda, ±lambda^2} for prime orders admitting a primitive cube root.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import json
import math
import random

SEED = 104001
POS_MODULI = (1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23)
NEG_MODULI = (-2, -3, -4, -5, -7, -8, -9, -11, -13)


def divides(r, x):
    return x == 0 if r == 0 else x % r == 0


def check_instance(r, eps, s1, s2, t1, t2, z1, z2, k1, k2, n, dinv):
    if not (divides(r, s1 * k1 - (z1 + t1 * n))
            and divides(r, s2 * k2 - (z2 + t2 * n))
            and divides(r, k2 - eps * k1)
            and divides(r, (eps * s2 * t1 - s1 * t2) * dinv - 1)):
        return None
    out1 = divides(r, (eps * s2 * t1 - s1 * t2) * n -
                   (s1 * z2 - eps * s2 * z1))
    out2 = divides(r, (s1 * z2 - eps * s2 * z1) * dinv - n)
    return bool(out1 and out2)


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


def build_valid(r, eps, s1, s2, t1, t2, k1, n, qk, q1, q2, dinv):
    D = eps * s2 * t1 - s1 * t2
    k2 = eps * k1 + r * qk
    z1 = s1 * k1 - t1 * n - r * q1
    z2 = s2 * k2 - t2 * n - r * q2
    return (r, eps, s1, s2, t1, t2, z1, z2, k1, k2, n, dinv)


def inv_mod(d, m):
    if m == 1:
        return 0
    if math.gcd(abs(d), m) != 1:
        return None
    return pow(d % m, -1, m)


def main():
    out = {
        "task": "T-11255",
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
        "g6_orbit_cases_checked": 0,
        "g6_orbit_cases_passed": 0,
        "g6_orbit_multipliers_checked": 0,
        "violations": 0,
    }
    # Deterministic grid over positive and negative moduli.
    for r in POS_MODULI + NEG_MODULI:
        m = abs(r)
        for eps in (-2, -1, 1, 2):
            for s1 in (0, 1, 2):
                for s2 in (0, 1, 2):
                    for t1 in (0, 1, 2):
                        for t2 in (0, 1):
                            D = eps * s2 * t1 - s1 * t2
                            dinv = inv_mod(D, m)
                            if dinv is None:
                                continue
                            for k1 in (-1, 0, 1):
                                for n in (-1, 0, 1):
                                    for qk in (-1, 0, 1):
                                        for q1 in (-1, 0, 1):
                                            q2 = -q1
                                            inst = build_valid(
                                                r, eps, s1, s2, t1, t2,
                                                k1, n, qk, q1, q2, dinv)
                                            res = check_instance(*inst)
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
    # Zero-modulus exact equality cases: 0 | x iff x = 0.
    for eps in (-1, 1):
        for s1 in (0, 1, 2):
            for s2 in (0, 1, 2):
                for t1 in (0, 1, 2):
                    for t2 in (0, 1):
                        D = eps * s2 * t1 - s1 * t2
                        if abs(D) != 1:
                            continue
                        dinv = D
                        for k1 in (-1, 0, 1):
                            for n in (-1, 0, 1):
                                for q1 in (-1, 0, 1):
                                    inst = build_valid(
                                        0, eps, s1, s2, t1, t2,
                                        k1, n, 0, q1, 0, dinv)
                                    res = check_instance(*inst)
                                    if res is None:
                                        out["violations"] += 1
                                    else:
                                        out["zero_modulus_cases_checked"] += 1
                                        if res:
                                            out["zero_modulus_cases_passed"] += 1
                                        else:
                                            out["violations"] += 1
    # Exact algebraic identities used by the Lean proof.
    out["identity_checks"] += 4
    for (eps, s1, s2, t1, t2, z1, z2, k1, k2, n, dinv) in (
            (1, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31),
            (-1, -3, 4, 6, -8, 9, -12, 15, -17, 21, 25)):
        D = eps * s2 * t1 - s1 * t2
        B = s1 * z2 - eps * s2 * z1
        comb = (s1 * s2 * (eps * k1 - k2) -
                (eps * s2 * (s1 * k1 - (z1 + t1 * n)) -
                 s1 * (s2 * k2 - (z2 + t2 * n))))
        if comb != D * n - B:
            out["identity_failures"] += 1
        if ((D * dinv - 1) * n - (D * n - B) * dinv) != B * dinv - n:
            out["identity_failures"] += 1
    # Deterministic random valid instances.
    rng = random.Random(SEED)
    mod_choices = [
        1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 97, 101, 1009, 9973,
        -2, -3, -4, -5, -7, -8, -9, -11, -13, -17, -19, -23, -101,
    ]
    for _ in range(5000):
        r = rng.choice(mod_choices)
        m = abs(r)
        eps = rng.randint(-6, 6)
        s1 = rng.randint(-20, 20)
        s2 = rng.randint(-20, 20)
        t1 = rng.randint(-20, 20)
        t2 = rng.randint(-20, 20)
        D = eps * s2 * t1 - s1 * t2
        dinv = inv_mod(D, m)
        if dinv is None:
            continue
        k1 = rng.randint(-100, 100)
        n = rng.randint(-100, 100)
        qk = rng.randint(-20, 20)
        q1 = rng.randint(-20, 20)
        q2 = rng.randint(-20, 20)
        inst = build_valid(r, eps, s1, s2, t1, t2,
                           k1, n, qk, q1, q2, dinv)
        res = check_instance(*inst)
        if res is None:
            out["violations"] += 1
            continue
        out["random_cases_checked"] += 1
        if res:
            out["random_cases_passed"] += 1
        else:
            out["violations"] += 1
        if m > 1 and not is_prime(m):
            out["random_composite_moduli_cases"] += 1
    # Six G6 scalar multipliers {±1, ±lambda, ±lambda^2} for actual prime
    # orders with a primitive cube root of unity modulo r.
    g6_orders = [(7, 2), (13, 3), (19, 7), (31, 5), (37, 10)]
    for r, lam in g6_orders:
        if not (is_prime(r) and (lam * lam + lam + 1) % r == 0):
            out["violations"] += 1
            continue
        orbit = [1, -1, lam, -lam,
                 (lam * lam) % r, (-(lam * lam)) % r]
        out["g6_orbit_multipliers_checked"] += len(orbit)
        for eps in orbit:
            for _ in range(12):
                s1 = rng.randrange(r)
                s2 = rng.randrange(r)
                t1 = rng.randrange(r)
                t2 = rng.randrange(r)
                D = (eps * s2 * t1 - s1 * t2) % r
                if D == 0:
                    continue
                dinv = pow(D, r - 2, r)
                k1 = rng.randrange(r)
                n = rng.randrange(r)
                qk = rng.randrange(r)
                q1 = rng.randrange(r)
                q2 = rng.randrange(r)
                inst = build_valid(r, eps, s1, s2, t1, t2,
                                   k1, n, qk, q1, q2, dinv)
                res = check_instance(*inst)
                if res is None:
                    out["violations"] += 1
                else:
                    out["g6_orbit_cases_checked"] += 1
                    if res:
                        out["g6_orbit_cases_passed"] += 1
                    else:
                        out["violations"] += 1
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
        and out["g6_orbit_cases_checked"] > 0
        and out["g6_orbit_cases_passed"] ==
            out["g6_orbit_cases_checked"]
        and out["g6_orbit_multipliers_checked"] >= 6
        and out["identity_checks"] == 4)
    print("T-11255 R1040.H1 G6-orbit ECDSA nonce-collision extraction verifier")
    print(f"grid={out['grid_cases_passed']}/{out['grid_cases_checked']} "
          f"neg={out['negative_modulus_cases_passed']}/"
          f"{out['negative_modulus_cases_checked']} "
          f"zero={out['zero_modulus_cases_passed']}/"
          f"{out['zero_modulus_cases_checked']} "
          f"random={out['random_cases_passed']}/{out['random_cases_checked']} "
          f"composite={out['random_composite_moduli_cases']} "
          f"g6={out['g6_orbit_cases_passed']}/"
          f"{out['g6_orbit_cases_checked']} "
          f"violations={out['violations']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

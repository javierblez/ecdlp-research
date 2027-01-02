#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11230 (ECDLP.R1144.H1).

Checks lossless Schnorr special-soundness extraction modulo r:

  h1: r | (s1 - (k + c1*n))
  h2: r | (s2 - (k + c2*n))
  h3: r | ((c2 - c1)*dinv - 1)

  implies
  c1: r | ((s2 - s1) - (c2 - c1)*n)
  c2: r | ((s2 - s1)*dinv - n)
  and the recovered-witness congruence r | (n - (s2 - s1)*dinv).

Tests:
  * exhaustive generated small-modulus positive and negative grids over
    integers (including prime and composite moduli);
  * zero-modulus exact-equality cases;
  * deterministic random valid instances across positive/negative and
    prime/composite moduli;
  * exact algebraic identity checks;
  * two certified prime-order short-Weierstrass curves over F_p, actual
    Schnorr transcript group equations [s_i]P = R + [c_i]Q, scalar recovery
    n_rec, and [n_rec]P = Q checks.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import json
import math
import random

SEED = 114401
CURVES = [
    (10007, 1, 28, 9851, (2, 5425)),
    (100003, 1, 5, 99707, (2, 13675)),
]


def divides(r, x):
    return x == 0 if r == 0 else x % r == 0


def check_instance(r, k, n, c1, s1, c2, s2, dinv):
    if not (divides(r, s1 - (k + c1 * n))
            and divides(r, s2 - (k + c2 * n))
            and divides(r, (c2 - c1) * dinv - 1)):
        return None
    out1 = divides(r, (s2 - s1) - (c2 - c1) * n)
    out2 = divides(r, (s2 - s1) * dinv - n)
    witness = divides(r, n - (s2 - s1) * dinv)
    return bool(out1 and out2 and witness)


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


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0 or y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    A = P
    while k > 0:
        if k & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        k >>= 1
    return R


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def main():
    out = {
        "task": "T-11230",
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
        "curves_certified": 0,
        "curve_targets_checked": 0,
        "curve_transcript_equations_ok": 0,
        "curve_extractions_ok": 0,
        "curve_extractions_total": 0,
        "violations": 0,
    }
    pos_moduli = (1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23)
    neg_moduli = (-2, -3, -4, -5, -7, -8, -9, -11, -13)
    for r in pos_moduli + neg_moduli:
        m = abs(r)
        for delta in range(-5, 6):
            if delta == 0:
                continue
            if m == 1:
                dinv = 0
            else:
                if math.gcd(abs(delta), m) != 1:
                    continue
                dinv = pow(delta % m, -1, m)
            for c1 in range(-1, 3):
                c2 = c1 + delta
                for k in range(-1, 3):
                    for n in range(-1, 3):
                        for q1 in (-1, 0, 1):
                            for q2 in (-1, 0, 1):
                                s1 = k + c1 * n + r * q1
                                s2 = k + c2 * n + r * q2
                                res = check_instance(
                                    r, k, n, c1, s1, c2, s2, dinv)
                                if res is None:
                                    out["violations"] += 1
                                else:
                                    out["grid_cases_checked"] += 1
                                    if r < 0:
                                        out["negative_modulus_cases_checked"] += 1
                                    if res:
                                        out["grid_cases_passed"] += 1
                                        if r < 0:
                                            out["negative_modulus_cases_passed"] += 1
                                    else:
                                        out["violations"] += 1
    # Zero-modulus exact equalities: 0 | x iff x = 0.
    # h1/h2 force s1 = k+c1*n and s2 = k+c2*n; h3 forces delta*dinv = 1.
    for n in range(-3, 4):
        for c1 in range(-2, 3):
            for c2 in range(-2, 3):
                delta = c2 - c1
                if delta not in (1, -1):
                    continue
                dinv = delta
                for k in range(-2, 3):
                    s1 = k + c1 * n
                    s2 = k + c2 * n
                    res = check_instance(0, k, n, c1, s1, c2, s2, dinv)
                    if res is None:
                        out["violations"] += 1
                    else:
                        out["zero_modulus_cases_checked"] += 1
                        if res:
                            out["zero_modulus_cases_passed"] += 1
                        else:
                            out["violations"] += 1
    # Exact algebraic identities (first cancellation; inverse-combination).
    out["identity_checks"] += 4
    for (k, n, c1, c2, s1, s2, dinv) in (
            (7, 13, 5, 19, 72, 254, 3),
            (-11, 4, -3, 8, 26, 71, 17)):
        lhs1 = (s2 - (k + c2 * n)) - (s1 - (k + c1 * n))
        rhs1 = (s2 - s1) - (c2 - c1) * n
        if lhs1 != rhs1:
            out["identity_failures"] += 1
        lhs2 = (s2 - s1) * dinv - n
        rhs2 = (((s2 - s1) - (c2 - c1) * n) * dinv +
                n * ((c2 - c1) * dinv - 1))
        if lhs2 != rhs2:
            out["identity_failures"] += 1
    # Deterministic random valid instances.
    rng = random.Random(SEED)
    mod_choices = [
        2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 97, 101, 1009, 9973,
        -2, -3, -4, -5, -7, -9, -11, -13, -17, -19, -23, -101,
    ]
    for _ in range(5000):
        r = rng.choice(mod_choices)
        m = abs(r)
        delta = rng.randint(-500, 500)
        if delta == 0 or math.gcd(abs(delta), m) != 1:
            continue
        dinv = pow(delta % m, -1, m)
        c1 = rng.randint(-300, 300)
        c2 = c1 + delta
        k = rng.randint(-300, 300)
        n = rng.randint(-300, 300)
        q1 = rng.randint(-20, 20)
        q2 = rng.randint(-20, 20)
        s1 = k + c1 * n + r * q1
        s2 = k + c2 * n + r * q2
        res = check_instance(r, k, n, c1, s1, c2, s2, dinv)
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
    # Actual prime-order curve transcript checks.
    for (p, a, b, r, P) in CURVES:
        exact_order = point_count(p, a, b)
        cert = (
            is_prime(p) and is_prime(r) and p > 3 and r != p
            and (4 * a ** 3 + 27 * b * b) % p != 0
            and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
            and exact_order == r
            and ec_mul(r, P, p, a) is None
        )
        if not cert:
            out["violations"] += 1
            continue
        out["curves_certified"] += 1
        for _ in range(6):
            n = rng.randrange(1, r)
            k = rng.randrange(1, r)
            c1 = rng.randrange(0, r)
            c2 = rng.randrange(0, r)
            delta = (c2 - c1) % r
            while delta == 0:
                c2 = (c2 + 1) % r
                delta = (c2 - c1) % r
            dinv = pow(delta, r - 2, r)
            s1 = (k + c1 * n) % r
            s2 = (k + c2 * n) % r
            Q = ec_mul(n, P, p, a)
            R = ec_mul(k, P, p, a)
            lhs1 = ec_mul(s1, P, p, a)
            rhs1 = ec_add(R, ec_mul(c1, Q, p, a), p, a)
            lhs2 = ec_mul(s2, P, p, a)
            rhs2 = ec_add(R, ec_mul(c2, Q, p, a), p, a)
            eq_ok = (lhs1 == rhs1 and lhs2 == rhs2)
            out["curve_targets_checked"] += 1
            out["curve_transcript_equations_ok"] += 1 if eq_ok else 0
            if not eq_ok:
                out["violations"] += 1
            n_rec = ((s2 - s1) % r) * dinv % r
            out["curve_extractions_total"] += 1
            if n_rec == n and ec_mul(n_rec, P, p, a) == Q:
                out["curve_extractions_ok"] += 1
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
        and out["curves_certified"] == len(CURVES)
        and out["curve_targets_checked"] == len(CURVES) * 6
        and out["curve_transcript_equations_ok"] ==
            out["curve_targets_checked"]
        and out["curve_extractions_ok"] == out["curve_extractions_total"]
        and out["identity_checks"] == 4)
    print("T-11230 R1144.H1 Schnorr special-soundness extraction verifier")
    print(f"grid={out['grid_cases_passed']}/{out['grid_cases_checked']} "
          f"neg={out['negative_modulus_cases_passed']}/"
          f"{out['negative_modulus_cases_checked']} "
          f"zero={out['zero_modulus_cases_passed']}/"
          f"{out['zero_modulus_cases_checked']} "
          f"random={out['random_cases_passed']}/{out['random_cases_checked']} "
          f"composite={out['random_composite_moduli_cases']} "
          f"curves={out['curves_certified']} "
          f"curve_targets={out['curve_targets_checked']} "
          f"curve_extractions={out['curve_extractions_ok']}/"
          f"{out['curve_extractions_total']} violations={out['violations']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-11271 (ECDLP.R1148.H1).

Checks algebraic k-sum relation extraction modulo r:

  h1: r | (A + B*n)
  h2: r | (B*B_inv - 1)

  implies
    r | (B*n - (-A))  and  r | ((-A)*B_inv - n).

Runs positive/negative/zero-modulus grids, deterministic random valid
instances, exact algebraic identity checks, and actual aggregate k-sum
point relations on two certified prime-order short-Weierstrass curves.

Final stdout line: ECDLP_RESULT_JSON: <flat timing-free scalar JSON>.
"""
import json
import math
import random

SEED = 114801
CURVES = [
    (10007, 1, 28, 9851, (2, 5425)),
    (100003, 1, 5, 99707, (2, 13675)),
]


def divides(r, x):
    return x == 0 if r == 0 else x % r == 0


def check_instance(r, A, B, Binv, n):
    if not (divides(r, A + B * n) and divides(r, B * Binv - 1)):
        return None
    return bool(divides(r, B * n - (-A)) and
                divides(r, (-A) * Binv - n))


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


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) % p * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, a, p)
        A = ec_add(A, A, a, p)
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


def inv_mod(a, m):
    if m == 1:
        return 0
    if math.gcd(a % m, m) != 1:
        return None
    return pow(a % m, -1, m)


def main():
    out = {
        "task": "T-11271",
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
        "ksum_relations_checked": 0,
        "ksum_relations_ok": 0,
        "ksum_extractions_ok": 0,
        "ksum_extractions_total": 0,
        "violations": 0,
    }
    pos_moduli = (1, 2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23)
    neg_moduli = (-2, -3, -4, -5, -7, -8, -9, -11, -13)
    for r in pos_moduli + neg_moduli:
        m = abs(r)
        for B in range(1, min(m, 8) + 1):
            Binv = inv_mod(B, m)
            if Binv is None:
                continue
            for n in range(-2, 3):
                for q in (-1, 0, 1):
                    A = r * q - B * n
                    res = check_instance(r, A, B, Binv, n)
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
    # Zero-modulus exact equalities: 0 | x iff x = 0.
    for B in (-2, -1, 1, 2):
        Binv = B if abs(B) == 1 else 0
        if B * Binv != 1:
            continue
        for n in range(-3, 4):
            A = -B * n
            res = check_instance(0, A, B, Binv, n)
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
    for (A, B, Binv, n) in ((7, 3, 5, 11), (-13, 4, 17, 9)):
        if B * n - (-A) != A + B * n:
            out["identity_failures"] += 1
        rhs = -((A + B * n) * Binv) + n * (B * Binv - 1)
        if (-A) * Binv - n != rhs:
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
        B = rng.randint(-100, 100)
        Binv = inv_mod(B, m)
        if Binv is None:
            continue
        n = rng.randint(-300, 300)
        q = rng.randint(-30, 30)
        A = r * q - B * n
        res = check_instance(r, A, B, Binv, n)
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
    # Actual aggregate k-sum relations on certified curves.
    for (p, a, b, r, P) in CURVES:
        exact_order = point_count(p, a, b)
        cert = (
            is_prime(p) and is_prime(r) and p > 3 and r != p
            and (4 * a ** 3 + 27 * b * b) % p != 0
            and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
            and exact_order == r
            and ec_mul(r, P, a, p) is None
        )
        if not cert:
            out["violations"] += 1
            continue
        out["curves_certified"] += 1
        for k in (3, 5, 7):
            for _ in range(3):
                n = rng.randrange(1, r)
                Q = ec_mul(n, P, a, p)
                bs = [rng.randrange(0, r) for _ in range(k)]
                while sum(bs) % r == 0:
                    bs[-1] = (bs[-1] + 1) % r
                As = [rng.randrange(0, r) for _ in range(k - 1)]
                partial = sum((As[i] + bs[i] * n) % r for i in range(k - 1))
                last_a = (-(partial) - bs[-1] * n) % r
                As.append(last_a)
                A = sum(As) % r
                B = sum(bs) % r
                Binv = pow(B, r - 2, r)
                # Actual group relation sum_i([a_i]P+[b_i]Q)=O.
                total = None
                for ai, bi in zip(As, bs):
                    term = ec_add(ec_mul(ai, P, a, p),
                                  ec_mul(bi, Q, a, p), a, p)
                    total = ec_add(total, term, a, p)
                rel_ok = (total is None and divides(r, A + B * n))
                out["ksum_relations_checked"] += 1
                if rel_ok:
                    out["ksum_relations_ok"] += 1
                else:
                    out["violations"] += 1
                n_rec = ((-A) % r) * Binv % r
                out["ksum_extractions_total"] += 1
                if n_rec == n and ec_mul(n_rec, P, a, p) == Q:
                    out["ksum_extractions_ok"] += 1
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
        and out["ksum_relations_ok"] == out["ksum_relations_checked"]
        and out["ksum_extractions_ok"] == out["ksum_extractions_total"]
        and out["identity_checks"] == 4)
    print("T-11271 R1148.H1 algebraic k-sum relation extraction verifier")
    print(f"grid={out['grid_cases_passed']}/{out['grid_cases_checked']} "
          f"neg={out['negative_modulus_cases_passed']}/"
          f"{out['negative_modulus_cases_checked']} "
          f"zero={out['zero_modulus_cases_passed']}/"
          f"{out['zero_modulus_cases_checked']} "
          f"random={out['random_cases_passed']}/{out['random_cases_checked']} "
          f"composite={out['random_composite_moduli_cases']} "
          f"curves={out['curves_certified']} "
          f"ksum={out['ksum_relations_ok']}/{out['ksum_relations_checked']} "
          f"extract={out['ksum_extractions_ok']}/"
          f"{out['ksum_extractions_total']} "
          f"violations={out['violations']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()

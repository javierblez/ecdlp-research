#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8113 (polynomial root bounds).

Over small prime fields, generates deterministic nonzero polynomials and
checks the root-factor theorem, finite root-product divisibility, root-set
cardinality <= natDegree, and the nonzero-evaluation-away-from-roots corollary.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json
import random


def trim(a, p):
    a = [x % p for x in a]
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a


def poly_mul(a, b, p):
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % p
    return trim(res, p)


def poly_deriv(a, p):
    if len(a) <= 1:
        return [0]
    return trim([(i * a[i]) % p for i in range(1, len(a))], p)


def poly_mod(a, b, p):
    a = trim(a[:], p)
    b = trim(b[:], p)
    inv_lead = pow(b[-1], -1, p)
    db = len(b) - 1
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        shift = len(a) - 1 - db
        coef = (a[-1] * inv_lead) % p
        if coef:
            for i in range(len(b)):
                a[i + shift] = (a[i + shift] - coef * b[i]) % p
        a = trim(a, p)
    return a


def poly_divides(d, f, p):
    return poly_mod(f, d, p) == [0]


def poly_eval(a, x, p):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def main():
    violations = 0
    rng = random.Random(81132026)
    primes = [101, 257, 509, 1009]
    root_factor_checks = prod_dvd_checks = root_count_checks = 0
    nonzero_eval_checks = 0
    for p in primes:
        for _ in range(80):
            deg = rng.randrange(1, 6)
            f = [rng.randrange(p) for _ in range(deg + 1)]
            f[deg] = rng.randrange(1, p)
            f = trim(f, p)
            true_deg = len(f) - 1
            roots = [x for x in range(p) if poly_eval(f, x, p) == 0]
            # root-factor theorem for each root
            ok = True
            for r in roots:
                d = [(-r) % p, 1]  # X - r
                if not poly_divides(d, f, p):
                    ok = False
                    break
            if ok:
                root_factor_checks += 1
            else:
                violations += 1
            # product of root factors divides f
            prod = [1]
            for r in roots:
                prod = poly_mul(prod, [(-r) % p, 1], p)
            if poly_divides(prod, f, p):
                prod_dvd_checks += 1
            else:
                violations += 1
            # root count bound
            if len(roots) <= true_deg:
                root_count_checks += 1
            else:
                violations += 1
            # nonzero eval away from roots: pick degree+1 points, at least one nonroot
            s = list(range(true_deg + 1))
            if any(poly_eval(f, x, p) != 0 for x in s):
                nonzero_eval_checks += 1
            else:
                violations += 1
    out = {
        "task": "T-8113",
        "ok": violations == 0 and root_factor_checks > 0,
        "violations": violations,
        "primes_checked": len(primes),
        "polynomials_per_prime": 80,
        "root_factor_theorem_checks": root_factor_checks,
        "root_product_divisibility_checks": prod_dvd_checks,
        "root_count_degree_bound_checks": root_count_checks,
        "nonzero_eval_away_checks": nonzero_eval_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8113 polynomial root bounds verifier: synthetic small prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

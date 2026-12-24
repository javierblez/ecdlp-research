#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8054 (Frobenius polynomial X^q-X).

Over small prime fields F_p, explicitly constructs the Frobenius polynomial
F(X) = X^p - X and the product PROD_a (X - a) over all a in F_p, checks
monicity, exact degree p, coefficient-wise equality, evaluation vanishing on
all p elements, full root-set cardinality p with distinct roots (derivative
-gcd), and emits flat timing-free scalar ECDLP_RESULT_JSON.
No named curves and no ECDLP complexity or security claim.
"""
import json


def trim(poly, p):
    poly = [c % p for c in poly]
    while len(poly) > 1 and poly[-1] == 0:
        poly.pop()
    return poly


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


def poly_gcd(a, b, p):
    a = trim(a, p)
    b = trim(b, p)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_mod(a, b, p)
    return a


def poly_eval(a, x, p):
    acc = 0
    for c in reversed(a):
        acc = (acc * x + c) % p
    return acc


def main():
    violations = 0
    primes = [3, 5, 7, 11, 13, 17, 19, 23]
    monic_checks = degree_checks = prod_checks = eval_checks = rootset_checks = 0
    for p in primes:
        # F(X) = X^p - X
        F = [0] * (p + 1)
        F[1] = (-1) % p
        F[p] = 1
        F = trim(F, p)
        if F[-1] == 1:
            monic_checks += 1
        else:
            violations += 1
        if len(F) - 1 == p:
            degree_checks += 1
        else:
            violations += 1
        # PROD_a (X - a) over all a in F_p
        prod = [1]
        for a in range(p):
            prod = poly_mul(prod, [(-a) % p, 1], p)
        prod = trim(prod, p)
        if prod == F:
            prod_checks += 1
        else:
            violations += 1
        # Evaluation vanishes for every a in F_p and root set is all p elements
        roots = []
        ok_eval = True
        for a in range(p):
            if poly_eval(F, a, p) == 0:
                roots.append(a)
            else:
                ok_eval = False
        if ok_eval:
            eval_checks += 1
        else:
            violations += 1
        # All p field elements are roots and there are no repeated roots:
        # gcd(F, F') must be constant (degree 0).
        deriv = poly_deriv(F, p)
        g = poly_gcd(F, deriv, p)
        if roots == list(range(p)) and len(g) - 1 == 0:
            rootset_checks += 1
        else:
            violations += 1
    out = {
        "task": "T-8054",
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "monic_checks": monic_checks,
        "degree_q_checks": degree_checks,
        "product_factorization_checks": prod_checks,
        "evaluation_vanishing_checks": eval_checks,
        "full_root_set_checks": rootset_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8054 Frobenius polynomial verifier: synthetic small prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

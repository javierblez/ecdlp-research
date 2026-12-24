#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for polynomial root/derivative multiplicity laws."""
import json
import itertools


def trim(c, p):
    c = [x % p for x in c]
    while c and c[-1] == 0:
        c.pop()
    return c


def eval_poly(c, x, p):
    acc = 0
    for coef in reversed(c):
        acc = (acc * x + coef) % p
    return acc


def deriv(c, p):
    if len(c) <= 1:
        return []
    return trim([(i * c[i]) % p for i in range(1, len(c))], p)


def div_by_linear(c, a, p):
    """Divide polynomial c by X - a; return (quotient, remainder)."""
    if not c:
        return [], 0
    deg = len(c) - 1
    if deg == 0:
        return [], c[0] % p
    q = [0] * deg
    carry = c[deg]
    q[deg - 1] = carry % p
    for i in range(deg - 1, 0, -1):
        carry = (c[i] + carry * a) % p
        q[i - 1] = carry % p
    rem = (c[0] + carry * a) % p
    return trim(q, p), rem


def multiplicity(c, a, p):
    m = 0
    cur = c
    while cur:
        q, r = div_by_linear(cur, a, p)
        if r != 0:
            break
        m += 1
        cur = q
    return m


def main():
    primes = [3, 5, 7, 11, 13]
    violations = 0
    polynomials_checked = 0
    root_checks = 0
    sq_dvd_checks = 0
    mult_pos_checks = 0
    mult_ge2_checks = 0
    mult_eq1_checks = 0
    for p in primes:
        for coeffs in itertools.product(range(p), repeat=4):
            c = trim(list(coeffs), p)
            if not c:
                continue
            polynomials_checked += 1
            dc = deriv(c, p)
            for a in range(p):
                root_checks += 1
                is_root = eval_poly(c, a, p) == 0
                d_root = eval_poly(dc, a, p) == 0
                q, r = div_by_linear(c, a, p)
                sq_dvd = (r == 0 and eval_poly(q, a, p) == 0)
                sq_dvd_checks += 1
                if sq_dvd != (is_root and d_root):
                    violations += 1
                m = multiplicity(c, a, p)
                mult_pos_checks += 1
                if (m > 0) != is_root:
                    violations += 1
                mult_ge2_checks += 1
                if (m >= 2) != (is_root and d_root):
                    violations += 1
                mult_eq1_checks += 1
                if (m == 1) != (is_root and not d_root):
                    violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "polynomials_checked": polynomials_checked,
        "root_checks": root_checks,
        "sq_dvd_iff_checks": sq_dvd_checks,
        "rootMultiplicity_pos_checks": mult_pos_checks,
        "rootMultiplicity_ge_two_checks": mult_ge2_checks,
        "rootMultiplicity_eq_one_checks": mult_eq1_checks,
        "named_curve_parameters_used": False,
    }
    print("Polynomial root/derivative multiplicity verifier: synthetic finite fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

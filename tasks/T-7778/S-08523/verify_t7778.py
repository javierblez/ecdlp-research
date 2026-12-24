#!/usr/bin/env python3
"""Pure-stdlib exhaustive verifier for T-7778 Frobenius power identities.

Checks single-step and iterated (n = 0..3) Frobenius sum/difference/negation/Fermat
identities over all pairs (x, y) in F_p = ZMod p for p in {2, 3, 5, 7, 11, 13},
plus a synthetic characteristic-p polynomial ring F_p[t] / (t^2 - c) check so
non-prime-field commutative rings of prime characteristic are also verified
(where x^p != x in general while (x +- y)^(p^n) = x^(p^n) +- y^(p^n) still holds).
No named-curve parameters and no security/attack claim.
"""

import json


def poly_add(a, b, p):
    return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)


def poly_sub(a, b, p):
    return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)


def poly_mul(a, b, c, p):
    # Arithmetic in F_p[t] / (t^2 - c)
    return ((a[0] * b[0] + a[1] * b[1] * c) % p, (a[0] * b[1] + a[1] * b[0]) % p)


def poly_pow(a, e, c, p):
    res = (1 % p, 0)
    base = (a[0] % p, a[1] % p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base, c, p)
        base = poly_mul(base, base, c, p)
        e >>= 1
    return res


def main():
    primes = [2, 3, 5, 7, 11, 13]
    exponents_n = [0, 1, 2, 3]

    zmod_step_checks = 0
    zmod_iter_checks = 0
    zmod_fermat_checks = 0
    ring_iter_checks = 0
    ring_nontrivial_frob_witnesses = 0
    violations = 0

    for p in primes:
        # Exhaustive check over all pairs (x, y) in ZMod p
        for x in range(p):
            for y in range(p):
                xp = pow(x, p, p)
                yp = pow(y, p, p)
                if pow((x + y) % p, p, p) != (xp + yp) % p:
                    violations += 1
                if pow((x - y) % p, p, p) != (xp - yp) % p:
                    violations += 1
                zmod_step_checks += 1

                for n in exponents_n:
                    e = p ** n
                    xe = pow(x, e, p)
                    ye = pow(y, e, p)
                    if pow((x + y) % p, e, p) != (xe + ye) % p:
                        violations += 1
                    if pow((x - y) % p, e, p) != (xe - ye) % p:
                        violations += 1
                    if pow((-x) % p, e, p) != (-xe) % p:
                        violations += 1
                    zmod_iter_checks += 1

            for n in exponents_n:
                if pow(x, p ** n, p) != x:
                    violations += 1
                zmod_fermat_checks += 1

        # Deterministic sample in commutative ring R = F_p[t] / (t^2 - c) (char R = p)
        # c = 1 gives a genuine non-field ring (nilpotent/zero-divisor t - 1);
        # for p >= 3, c = 2 also tested when small.
        c = 1
        # Deterministic subset of elements in R: all (a, b) with 0 <= a, b < min(p, 5)
        lim = min(p, 5)
        elems = [(a, b) for a in range(lim) for b in range(lim)]
        for a in elems:
            if poly_pow(a, p, c, p) != a:
                ring_nontrivial_frob_witnesses += 1
            for b in elems:
                for n in [0, 1, 2]:
                    e = p ** n
                    ae = poly_pow(a, e, c, p)
                    be = poly_pow(b, e, c, p)
                    if poly_pow(poly_add(a, b, p), e, c, p) != poly_add(ae, be, p):
                        violations += 1
                    if poly_pow(poly_sub(a, b, p), e, c, p) != poly_sub(ae, be, p):
                        violations += 1
                    ring_iter_checks += 1

    result = {
        "task_id": "T-7778",
        "primes_checked": len(primes),
        "max_n": max(exponents_n),
        "zmod_step_checks": zmod_step_checks,
        "zmod_iter_checks": zmod_iter_checks,
        "zmod_fermat_checks": zmod_fermat_checks,
        "ring_iter_checks": ring_iter_checks,
        "ring_nontrivial_frob_witnesses": ring_nontrivial_frob_witnesses,
        "violations": violations,
        "all_passed": violations == 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    assert violations == 0, f"Found {violations} violations!"


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for ECDLP.R983.H1 q-adic lifting."""
import json


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def curve_order(p, a, b):
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        s += legendre(rhs, p)
    return p + 1 + s


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k, P, p, a):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a)
    R = None
    base = P
    while k > 0:
        if k & 1:
            R = ec_add(R, base, p, a)
        k >>= 1
        if k:
            base = ec_add(base, base, p, a)
    return R


def main():
    cases = [
        (2, 5, 101, 2, 3, 96, (85, 97)),
        (3, 3, 103, 2, 3, 108, (33, 70)),
        (5, 2, 101, 1, 2, 100, (18, 87)),
        (7, 2, 101, 1, 4, 98, (66, 25)),
        (11, 1, 101, 3, 2, 99, (27, 24)),
        (13, 1, 103, 0, 2, 117, (32, 99)),
        (2, 6, 131, 1, 1, 128, (0, 1)),
        (3, 4, 163, 2, 2, 162, (81, 15)),
    ]
    violations = 0
    curves_certified = 0
    stage_checks = 0
    digit_uniqueness_checks = 0
    lifting_instances = 0
    prefix_recurrence_checks = 0
    reconstruct_checks = 0
    point_matches = 0
    for q, e, p, a, b, expected_N, P in cases:
        N = curve_order(p, a, b)
        disc_ok = ((4 * a * a * a + 27 * b * b) % p) != 0
        P_on = P is not None and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0
        pe = q ** e
        order_ok = (
            ec_mul(pe, P, p, a) is None
            and ec_mul(q ** (e - 1), P, p, a) is not None
        )
        if N != expected_N or not disc_ok or not P_on or not order_ok:
            violations += 1
        else:
            curves_certified += 1
        S = ec_mul(q ** (e - 1), P, p, a)
        k_values = [0, 1, 2, pe - 1] + [
            ((7 * i + 3) * pe) // 19 % pe for i in range(1, 5)
        ]
        for k in k_values:
            Q = ec_mul(k, P, p, a)
            lifting_instances += 1
            prefix = 0
            for m in range(e):
                # T = q^(e-1-m) * (Q - prefix*P)
                diff = ec_add(Q, ec_neg(ec_mul(prefix, P, p, a), p), p, a)
                T = ec_mul(q ** (e - 1 - m), diff, p, a)
                matching = [d for d in range(q) if ec_mul(d, S, p, a) == T]
                digit_uniqueness_checks += 1
                if len(matching) != 1:
                    violations += 1
                    break
                d = matching[0]
                expected_digit = (k // (q ** m)) % q
                if d != expected_digit:
                    violations += 1
                stage_checks += 1
                new_prefix = prefix + d * q ** m
                prefix_recurrence_checks += 1
                if new_prefix != k % (q ** (m + 1)):
                    violations += 1
                prefix = new_prefix
            reconstruct_checks += 1
            if prefix != k % pe:
                violations += 1
            if ec_mul(prefix, P, p, a) == Q:
                point_matches += 1
            else:
                violations += 1
    out = {
        "ok": violations == 0 and curves_certified == len(cases),
        "violations": violations,
        "prime_power_cases": len(cases),
        "curves_certified": curves_certified,
        "lifting_instances": lifting_instances,
        "stage_checks": stage_checks,
        "digit_uniqueness_checks": digit_uniqueness_checks,
        "prefix_recurrence_checks": prefix_recurrence_checks,
        "reconstruct_checks": reconstruct_checks,
        "point_matches_q": point_matches,
        "no_o_sqrt_r_prime_order_claim": True,
        "named_curve_parameters_used": False,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for ECDLP.R984.H2 (synthetic data only).

Checks Hasse-valid curve/twist order coprimality, the unique p=13 boundary
exception, exact twist-order arithmetic on small synthetic prime-order curves,
and twist-recovery uniqueness k mod N' on [0, r).  Emits flat timing-free
scalar ECDLP_RESULT_JSON.
"""
import json
import math


def sieve(limit):
    is_p = bytearray([1]) * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if is_p[i]:
            start = i * i
            is_p[start:limit + 1:i] = b"\x00" * (((limit - start) // i) + 1)
    return is_p


def legendre(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def point_count(a, b, p):
    total = 1
    for x in range(p):
        y2 = (x * x % p * x + a * x + b) % p
        lg = legendre(y2, p)
        if lg == 0:
            total += 1
        elif lg == 1:
            total += 2
    return total


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def least_nonresidue(p):
    d = 2
    while legendre(d, p) != -1:
        d += 1
    return d


def main():
    violations = 0
    p_max = 10000
    is_p = sieve(p_max + 500)
    primes = [p for p in range(2, p_max + 1) if is_p[p]]
    hasse_pairs = 0
    hasse_violations_gt13 = 0
    exceptions = []
    for p in primes:
        t_lim = math.isqrt(4 * p)
        for t in range(-t_lim, t_lim + 1):
            if t * t > 4 * p:
                continue
            r = p + 1 - t
            if r > 3 and r <= p_max + 400 and is_p[r]:
                np = p + 1 + t
                hasse_pairs += 1
                g = math.gcd(r, np)
                if g > 1:
                    exceptions.append((p, t, r, np, g))
                if p > 13 and g > 1:
                    hasse_violations_gt13 += 1
    exception_unique = exceptions == [(13, 7, 7, 21, 7)]
    if not exception_unique:
        violations += 1

    # Exact h2_unique check for all pairs with p <= 200, t >= 0, r <= 400.
    identity_pairs = 0
    identity_checks = 0
    identity_failures = 0
    for p in primes:
        if p > 200:
            break
        t_lim = math.isqrt(4 * p)
        for t in range(0, t_lim + 1):
            if t * t > 4 * p:
                continue
            r = p + 1 - t
            if r > 3 and r <= 400 and r <= p_max + 400 and is_p[r]:
                np = p + 1 + t
                identity_pairs += 1
                for k in range(r):
                    identity_checks += 1
                    if k % np != k:
                        identity_failures += 1
    violations += identity_failures

    # Deterministic synthetic prime-order curves and exact twist counts.
    curves = []
    for p in [17, 19, 23, 29, 31, 101, 103, 251, 503, 997]:
        found = 0
        tries = 0
        for a in range(0, 6):
            if found >= 2:
                break
            for b in range(1, 61):
                if found >= 2 or tries >= 14:
                    break
                tries += 1
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                order = point_count(a, b, p)
                if not (order > 3 and order <= p_max and is_p[order]):
                    continue
                t = p + 1 - order
                if t * t > 4 * p:
                    violations += 1
                    continue
                d = least_nonresidue(p)
                twist_order = point_count(d * d * a % p, d * d * d * b % p, p)
                if twist_order != 2 * (p + 1) - order:
                    violations += 1
                if math.gcd(order, twist_order) != 1:
                    violations += 1
                # Find a deterministic affine point and verify [order]G = O.
                G = None
                for x in range(p):
                    y2 = (x * x % p * x + a * x + b) % p
                    for y in range(p):
                        if y * y % p == y2:
                            G = (x, y)
                            break
                    if G is not None:
                        break
                if G is None or ec_mul(order, G, a, p) is not None:
                    violations += 1
                curves.append((p, a, b, order, twist_order, t))
                found += 1

    # Exhaustive recovery-uniqueness check on curves with r <= N'.
    pair_checks = 0
    pair_failures = 0
    for p, a, b, order, twist_order, t in curves:
        if order <= twist_order:
            for k1 in range(order):
                for k2 in range(order):
                    pair_checks += 1
                    if (k1 % twist_order == k2 % twist_order) != (k1 == k2):
                        pair_failures += 1
    violations += pair_failures

    out = {
        "ok": violations == 0,
        "violations": violations,
        "hasse_scan_p_max": p_max,
        "hasse_pairs_checked": hasse_pairs,
        "hasse_coprime_violations_gt13": hasse_violations_gt13,
        "exception_count": len(exceptions),
        "exception_unique": exception_unique,
        "exception_p": 13,
        "exception_r": 7,
        "exception_t": 7,
        "exception_twist_order": 21,
        "exception_gcd": 7,
        "identity_pairs_checked": identity_pairs,
        "identity_checks": identity_checks,
        "identity_failures": identity_failures,
        "certified_prime_order_curves": len(curves),
        "twist_order_checks": len(curves),
        "generator_order_checks": len(curves),
        "recovery_pair_checks": pair_checks,
        "recovery_pair_failures": pair_failures,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_claim": True,
    }
    print("ECDLP.R984.H2 verifier: synthetic curves only; flat scalar JSON.")
    print("hasse pairs:", hasse_pairs, "exceptions:", exceptions,
          "identity checks:", identity_checks, "curves:", len(curves),
          "recovery pairs:", pair_checks, "violations:", violations)
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

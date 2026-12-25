#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8639:
Euler four-square identity (quaternion norm multiplicativity) over Z and F_p:
  (a^2+b^2+c^2+d^2)*(e^2+f^2+g^2+h^2) =
    (a*e - b*f - c*g - d*h)^2 +
    (a*f + b*e + c*h - d*g)^2 +
    (a*g - b*h + c*e + d*f)^2 +
    (a*h + b*g - c*f + d*e)^2
Checks 2500 deterministic integer 8-tuples in [-100, 100], explicit boundary tuples,
and 1000 modular tuples per prime 101, 1009, 10007.
No named curves and no ECDLP complexity or security claim.
"""
import json
import random


def qmul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def qconj(q):
    a, b, c, d = q
    return (a, -b, -c, -d)


def qnorm(q):
    a, b, c, d = q
    return a * a + b * b + c * c + d * d


def check_euler_int(p, q):
    prod = qmul(p, q)
    lhs = qnorm(p) * qnorm(q)
    rhs = qnorm(prod)
    # Also check conjugate form N(p * conj(q)) == N(p)*N(q) and conj(p*q) == conj(q)*conj(p)
    conj_ok = qnorm(qmul(p, qconj(q))) == lhs
    antihom_ok = qconj(prod) == qmul(qconj(q), qconj(p))
    return (lhs == rhs) and conj_ok and antihom_ok


def check_euler_mod(p, q, mod):
    a, b, c, d = p
    e, f, g, h = q
    lhs = ((a * a + b * b + c * c + d * d) % mod) * ((e * e + f * f + g * g + h * h) % mod) % mod
    u0 = (a * e - b * f - c * g - d * h) % mod
    u1 = (a * f + b * e + c * h - d * g) % mod
    u2 = (a * g - b * h + c * e + d * f) % mod
    u3 = (a * h + b * g - c * f + d * e) % mod
    rhs = (u0 * u0 + u1 * u1 + u2 * u2 + u3 * u3) % mod
    return lhs == rhs


def main() -> None:
    violations = 0
    rng = random.Random(20268639)

    # 1. 2500 deterministic integer 8-tuples in [-100, 100]
    int_random_ok = 0
    int_assoc_ok = 0
    for i in range(2500):
        p = tuple(rng.randint(-100, 100) for _ in range(4))
        q = tuple(rng.randint(-100, 100) for _ in range(4))
        if check_euler_int(p, q):
            int_random_ok += 1
        else:
            violations += 1
        if i < 200:
            r = tuple(rng.randint(-100, 100) for _ in range(4))
            if qmul(qmul(p, q), r) == qmul(p, qmul(q, r)):
                int_assoc_ok += 1
            else:
                violations += 1

    # 2. Boundary tuples: zero, basis units {+-1, +-i, +-j, +-k}, extremes {+-100}, Brahmagupta-Fibonacci
    basis = [
        (0, 0, 0, 0),
        (1, 0, 0, 0), (-1, 0, 0, 0),
        (0, 1, 0, 0), (0, -1, 0, 0),
        (0, 0, 1, 0), (0, 0, -1, 0),
        (0, 0, 0, 1), (0, 0, 0, -1),
        (1, 1, 1, 1), (-1, -1, -1, -1),
        (100, 100, 100, 100), (-100, 100, -100, 100),
        (100, 0, 0, -100), (0, 100, -100, 0),
        (100, -100, 0, 0),
    ]
    boundary_ok = 0
    for p in basis:
        for q in basis:
            if check_euler_int(p, q):
                boundary_ok += 1
            else:
                violations += 1
            # Also verify q * conj(q) == (N(q), 0, 0, 0)
            if p == q:
                if qmul(p, qconj(p)) != (qnorm(p), 0, 0, 0):
                    violations += 1

    # 3. 1000 modular tuples per prime in (101, 1009, 10007)
    primes = (101, 1009, 10007)
    mod_ok_per_prime = {}
    mod_total_ok = 0
    for mod in primes:
        ok = 0
        for _ in range(1000):
            p = tuple(rng.randrange(mod) for _ in range(4))
            q = tuple(rng.randrange(mod) for _ in range(4))
            if check_euler_mod(p, q, mod):
                ok += 1
                mod_total_ok += 1
            else:
                violations += 1
        mod_ok_per_prime[mod] = ok

    res = {
        "boundary_tuples_ok": boundary_ok,
        "int_assoc_ok": int_assoc_ok,
        "int_random_tuples_ok": int_random_ok,
        "mod_10007_ok": mod_ok_per_prime[10007],
        "mod_1009_ok": mod_ok_per_prime[1009],
        "mod_101_ok": mod_ok_per_prime[101],
        "mod_total_ok": mod_total_ok,
        "primes_verified": len(primes),
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()

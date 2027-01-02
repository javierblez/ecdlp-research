#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for ECDLP.R1038.H1.

Checks:
1. Exhaustive small-integer grid and fixed-seed random instances of the
   integer divisibility extraction theorem over many moduli (prime and
   composite), including all six G6 eigenvalues +-1, +-lam, +-lam^2.
2. The exact algebraic identities used in the Lean proof.
3. Concrete prime-order j=0 CM curves E_b/F_p: y^2 = x^3 + b over
   pseudo-Mersenne primes p = 2^k - c, p = 1 mod 3, cofactor h = 1,
   phi(x,y) = (beta x, y), phi(P) = [lam]P, and full G6-orbit extraction
   for all six eigenvalues.
Prints a compact JSON object on the final stdout line.
"""
import json
import random

random.seed(1038)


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


def check_instance(r, eps, n, k, e1, e2, s1, s2, dinv):
    """Return True iff the theorem conclusion matches the hypotheses."""
    h1 = (s1 - (k + e1 * n)) % r == 0
    h2 = (s2 - (eps * k + e2 * n)) % r == 0
    h3 = ((e2 - eps * e1) * dinv - 1) % r == 0
    if not (h1 and h2 and h3):
        return None
    c1 = ((s2 - eps * s1) - (e2 - eps * e1) * n) % r == 0
    c2 = ((s2 - eps * s1) * dinv - n) % r == 0
    return c1 and c2


# ---------------------------------------------------------------- 1. identities
identity_checks = 0
for _ in range(20000):
    r, eps, n, k, e1, e2, s1, s2, dinv = [random.randint(-10**6, 10**6)
                                          for _ in range(9)]
    if r == 0:
        continue
    lhs1 = (s2 - (eps * k + e2 * n)) - eps * (s1 - (k + e1 * n))
    rhs1 = (s2 - eps * s1) - (e2 - eps * e1) * n
    assert lhs1 == rhs1
    lhs2 = (s2 - eps * s1) * dinv - n
    rhs2 = ((s2 - eps * s1) - (e2 - eps * e1) * n) * dinv + n * (
        (e2 - eps * e1) * dinv - 1)
    assert lhs2 == rhs2
    identity_checks += 1

# ------------------------------------------------- 2. exhaustive / random grid
grid_checked = 0
grid_violations = 0
moduli = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 97]
for r in moduli:
    for eps in [-2, -1, 0, 1, 2, 3, 6]:
        for n in range(0, 4):
            for k in range(0, 4):
                for e1 in range(0, 3):
                    for e2 in range(0, 3):
                        delta = e2 - eps * e1
                        if delta % r == 0:
                            continue
                        dinv = pow(delta % r, -1, r)
                        s1 = (k + e1 * n) % r
                        s2 = (eps * k + e2 * n) % r
                        res = check_instance(r, eps, n, k, e1, e2, s1, s2, dinv)
                        grid_checked += 1
                        if res is not True:
                            grid_violations += 1
                        # Also test arbitrary lifted representatives.
                        lift = lambda v: v + r * random.randint(-3, 3)
                        res2 = check_instance(r, eps, lift(n), lift(k),
                                              lift(e1), lift(e2),
                                              lift(s1), lift(s2), dinv)
                        grid_checked += 1
                        if res2 is not True:
                            grid_violations += 1

random_checked = 0
random_violations = 0
for _ in range(20000):
    r = random.choice([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 101, 1009])
    eps = random.randint(-10**6, 10**6)
    n = random.randint(-10**9, 10**9)
    k = random.randint(-10**9, 10**9)
    e1 = random.randint(-10**6, 10**6)
    e2 = random.randint(-10**6, 10**6)
    delta = (e2 - eps * e1) % r
    if delta == 0:
        continue
    dinv = pow(delta, -1, r)
    s1 = k + e1 * n + r * random.randint(-10**4, 10**4)
    s2 = eps * k + e2 * n + r * random.randint(-10**4, 10**4)
    res = check_instance(r, eps, n, k, e1, e2, s1, s2, dinv)
    random_checked += 1
    if res is not True:
        random_violations += 1


# --------------------------------------- 3. elliptic curve / G6 certificates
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
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, a, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def count_points(a, b, p):
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1:
            cnt += 2
    return cnt


def find_point_of_order(r, a, b, p):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            P = (x, 0)
            if P[1] != 0 and ec_mul(r, P, a, p) is None:
                return P
            continue
        if pow(rhs, (p - 1) // 2, p) != 1:
            continue
        # Tonelli-Shanks simple since p small
        y = None
        for yy in range(p):
            if yy * yy % p == rhs:
                y = yy
                break
        if y is None:
            continue
        P = (x, y)
        if ec_mul(r, P, a, p) is None:
            return P
    return None


def check_curve(k, c, b, expected_p, expected_r):
    p = 2 ** k - c
    assert p == expected_p and is_prime(p), (p, expected_p)
    assert p % 3 == 1
    assert 4 * 0 + 27 * b * b % p != 0
    N = count_points(0, b, p)
    assert N == expected_r and is_prime(N), (N, expected_r)
    r = N
    # beta root of beta^2 + beta + 1 = 0 mod p
    beta = next(x for x in range(p) if (x * x + x + 1) % p == 0)
    # lambda root of lam^2 + lam + 1 = 0 mod r
    roots = [x for x in range(r) if (x * x + x + 1) % r == 0]
    assert len(roots) == 2
    P = find_point_of_order(r, 0, b, p)
    assert P is not None
    # phi(P) = (beta*x mod p, y); pick the eigenvalue lambda with phi(P)=[lam]P.
    phiP = (beta * P[0] % p, P[1])
    lam = next(x for x in roots if ec_mul(x, P, 0, p) == phiP)
    assert (lam * lam + lam + 1) % r == 0
    # phi has order 3 on P: phi^2(P) = [lam^2]P and P + phiP + phi^2(P) = O
    phi2P = ec_mul(lam * lam, P, 0, p)
    assert (beta * phiP[0] % p, phiP[1]) == phi2P
    assert ec_add(ec_add(P, phiP, 0, p), phi2P, 0, p) is None
    assert phi2P != P and phi2P != phiP
    # orbit points: ±P, ±phiP, ±phi^2P, all distinct
    orbit = {P, (P[0], (-P[1]) % p), phiP, (phiP[0], (-phiP[1]) % p),
             phi2P, (phi2P[0], (-phi2P[1]) % p)}
    assert len(orbit) == 6
    eigs = [1, -1, lam, -lam, lam * lam % r, -(lam * lam) % r]
    assert len({e % r for e in eigs}) == 6
    # all six satisfy lam^2 + lam + 1 = 0 relation for lam^2
    assert (lam * lam + lam + 1) % r == 0
    # deterministic transcript extraction for all six eigenvalues
    cases = 0
    for eps in eigs:
        for trial in range(10):
            n = random.randrange(r)
            kk = random.randrange(r)
            e1 = random.randrange(r)
            e2 = random.randrange(r)
            delta = (e2 - eps * e1) % r
            if delta == 0:
                continue
            dinv = pow(delta, -1, r)
            s1 = (kk + e1 * n) % r
            s2 = (eps * kk + e2 * n) % r
            assert check_instance(r, eps, n, kk, e1, e2, s1, s2, dinv) is True
            # verify recovered witness n from extracted scalar
            rec = (s2 - eps * s1) * dinv % r
            assert rec == n
            cases += 1
    return {"k": k, "c": c, "p": p, "b": b, "r": r, "beta": beta,
            "lambda": lam, "eigenvalues": eigs, "extraction_cases": cases}


curves = []
curves.append(check_curve(5, 1, 3, 31, 43))
curves.append(check_curve(7, 1, 29, 127, 109))
curves.append(check_curve(13, 1, 7, 8191, 8011))

ok = (grid_violations == 0 and random_violations == 0)
result = {
    "ok": ok,
    "identity_checks": identity_checks,
    "grid_checked": grid_checked,
    "grid_violations": grid_violations,
    "random_checked": random_checked,
    "random_violations": random_violations,
    "curves": curves,
}
print(json.dumps(result, sort_keys=True))

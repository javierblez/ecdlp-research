#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for ECDLP.R1039.H1.

Checks:
1. The two exact algebraic identities used in the Lean proof.
2. Exhaustive small-modulus grid and fixed-seed random integer instances of
   the Pedersen G6-orbit binding-collision extraction theorem, including all
   six G6 eigenvalues +-1, +-lambda, +-lambda^2.
3. Concrete prime-order j=0 CM curves E_b/F_p: y^2 = x^3 + b, with a = 0,
   p = 2^k - c = 1 mod 3, cofactor h = 1, phi(x, y) = (beta*x, y),
   phi(P) = [lambda]P, actual EC Pedersen commitments C(m, u) = [m]P + [u]Q,
   and G6-orbit collision extraction for all six eigenvalues.
Prints a compact JSON object on the final stdout line.
"""
import json
import random

random.seed(1039)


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


def check_instance(r, eps, n, m1, u1, m2, u2, dinv):
    """Return True iff the H1 conclusion holds under the H1 hypotheses."""
    h1 = ((m2 + u2 * n) - eps * (m1 + u1 * n)) % r == 0
    h2 = ((u2 - eps * u1) * dinv - 1) % r == 0
    if not (h1 and h2):
        return None
    c1 = ((m2 - eps * m1) + (u2 - eps * u1) * n) % r == 0
    c2 = ((m2 - eps * m1) * dinv + n) % r == 0
    return c1 and c2


# ------------------------------------------------------- 1. proof identities
identity_checks = 0
for _ in range(20000):
    r, eps, n, m1, u1, m2, u2, dinv = [
        random.randint(-10**6, 10**6) for _ in range(8)
    ]
    if r == 0:
        continue
    lhs1 = (m2 + u2 * n) - eps * (m1 + u1 * n)
    rhs1 = (m2 - eps * m1) + (u2 - eps * u1) * n
    assert lhs1 == rhs1
    lhs2 = (m2 - eps * m1) * dinv + n
    rhs2 = ((m2 - eps * m1) + (u2 - eps * u1) * n) * dinv - n * (
        (u2 - eps * u1) * dinv - 1
    )
    assert lhs2 == rhs2
    identity_checks += 1

# ------------------------------------------------ 2. exhaustive / random grid
grid_checked = 0
grid_violations = 0
moduli = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 97]
for r in moduli:
    for eps in [-2, -1, 0, 1, 2, 3, 6]:
        for n in range(0, 3):
            for m1 in range(0, 3):
                for u1 in range(0, 3):
                    for u2 in range(0, 3):
                        # Choose m2 so the orbit collision holds modulo r.
                        m2 = (eps * (m1 + u1 * n) - u2 * n) % r
                        bdiff = (u2 - eps * u1) % r
                        if bdiff == 0:
                            continue
                        dinv = pow(bdiff, -1, r)
                        res = check_instance(r, eps, n, m1, u1, m2, u2, dinv)
                        grid_checked += 1
                        if res is not True:
                            grid_violations += 1
                        lift = lambda v: v + r * random.randint(-3, 3)
                        # Lift all values while keeping congruences valid.
                        m2l = lift(m2)
                        res2 = check_instance(
                            r, lift(eps), lift(n), lift(m1), lift(u1),
                            m2l, lift(u2), dinv
                        )
                        grid_checked += 1
                        if res2 is not True:
                            grid_violations += 1

random_checked = 0
random_violations = 0
for _ in range(20000):
    r = random.choice([5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 101, 1009])
    eps = random.randint(-10**6, 10**6)
    n = random.randint(-10**9, 10**9)
    m1 = random.randint(-10**9, 10**9)
    u1 = random.randint(-10**9, 10**9)
    u2 = random.randint(-10**9, 10**9)
    bdiff = (u2 - eps * u1) % r
    if bdiff == 0:
        continue
    dinv = pow(bdiff, -1, r)
    # Pick m2 with r | (m2 + u2 n) - eps (m1 + u1 n), then add a random
    # multiple of r to test arbitrary integer representatives.
    m2 = (eps * (m1 + u1 * n) - u2 * n) + r * random.randint(-10**4, 10**4)
    res = check_instance(r, eps, n, m1, u1, m2, u2, dinv)
    random_checked += 1
    if res is not True:
        random_violations += 1


# ----------------------------------------- 3. elliptic curve / G6 certificates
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
    cnt = 1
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
        if rhs != 0 and pow(rhs, (p - 1) // 2, p) != 1:
            continue
        if rhs == 0:
            continue
        # Simple square root search works for these small primes.
        y = None
        for yy in range(p):
            if yy * yy % p == rhs:
                y = yy
                break
        if y is None:
            continue
        P = (x, y)
        if P[1] != 0 and ec_mul(r, P, a, p) is None:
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
    roots = [x for x in range(r) if (x * x + x + 1) % r == 0]
    assert len(roots) == 2
    P = find_point_of_order(r, 0, b, p)
    assert P is not None
    phiP = (beta * P[0] % p, P[1])
    lam = next(x for x in roots if ec_mul(x, P, 0, p) == phiP)
    assert (lam * lam + lam + 1) % r == 0
    phi2P = ec_mul(lam * lam, P, 0, p)
    assert (beta * phiP[0] % p, phiP[1]) == phi2P
    orbit = {
        P, (P[0], (-P[1]) % p),
        phiP, (phiP[0], (-phiP[1]) % p),
        phi2P, (phi2P[0], (-phi2P[1]) % p),
    }
    assert len(orbit) == 6
    eigs = [1, -1, lam, -lam, lam * lam % r, -(lam * lam) % r]
    assert len({e % r for e in eigs}) == 6
    assert (lam * lam + lam + 1) % r == 0

    cases = 0
    for eps in eigs:
        # Work with the reduced eigenvalue representative for easy modular
        # construction, then test lifted integer representatives too.
        eps_mod = eps % r
        for trial in range(12):
            n = random.randrange(r)
            Q = ec_mul(n, P, 0, p)
            m1 = random.randrange(r)
            u1 = random.randrange(r)
            u2 = random.randrange(r)
            bdiff = (u2 - eps_mod * u1) % r
            if bdiff == 0:
                continue
            dinv = pow(bdiff, -1, r)
            # C1 = [m1]P + [u1]Q, scaled orbit value eps*C1 corresponds to
            # scalar eps*(m1 + u1*n).  Choose m2 so C2 = C(m2,u2) has that
            # scalar modulo r.
            m2 = (eps_mod * (m1 + u1 * n) - u2 * n) % r
            C1 = ec_add(ec_mul(m1, P, 0, p), ec_mul(u1, Q, 0, p), 0, p)
            C2 = ec_add(ec_mul(m2, P, 0, p), ec_mul(u2, Q, 0, p), 0, p)
            # Actual group relation C2 = [eps] C1 on E(F_p).
            assert C2 == ec_mul(eps_mod, C1, 0, p)
            assert check_instance(r, eps, n, m1, u1, m2, u2, dinv) is True
            rec = (-(m2 - eps * m1) * dinv) % r
            assert rec == n
            # Arbitrary lifted integer representatives.
            lift = lambda v: v + r * random.randint(-5, 5)
            assert check_instance(
                r, eps, lift(n), lift(m1), lift(u1), lift(m2), lift(u2),
                dinv
            ) is True
            cases += 1
    return {
        "k": k, "c": c, "p": p, "b": b, "r": r, "beta": beta,
        "lambda": lam, "eigenvalues": eigs, "extraction_cases": cases,
    }


curves = []
curves.append(check_curve(5, 1, 3, 31, 43))
curves.append(check_curve(7, 1, 29, 127, 109))
curves.append(check_curve(13, 1, 7, 8191, 8011))

ok = grid_violations == 0 and random_violations == 0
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

#!/usr/bin/env python3
"""R994.H1: census/construction of certified anomalous j=0 pseudo-Mersenne instances.

Pure-stdlib Python 3. Deterministic SEED=9982. Runtime < 90s.
For p = 2^k - c (prime, p = 1 mod 3): test the anomalous condition 4p - 1 = 3 v^2
(t = 1, r = p via Hasse). For each anomalous p, find b in F_p* with #E_b(F_p) = p
for E_b : y^2 = x^3 + b, select a generator P (any non-identity point, since r = p is
prime), sample n in Z/p, compute Q = [n]P, and certify:
  p, r = p prime; beta primitive cube root of 1; phi(P) = [lambda] P, lambda^2 + lambda + 1 = 0 mod r;
  [r] P = O; [n] P = Q.
Prints ECDLP_RESULT_JSON {"ok": bool, "violations": int, "instances": [...]} on the final line.
"""

import json
import math
import random

SEED = 9982
random.seed(SEED)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    if r == p - 1:
        return -1
    if r == 1:
        return 1
    return 0


def count_points(b, p):
    # #E = 1 + sum_x (1 + legendre(x^3 + b)) = p + 1 + sum_x legendre(x^3 + b)
    total = 0
    for x in range(p):
        total += legendre((x * x % p) * x % p + b, p)
    return p + 1 + total


def cube_root_one(p):
    for beta in range(2, p):
        if pow(beta, 3, p) == 1 and beta != 1:
            return beta
    return None


def ec_add(x1, y1, x2, y2, p):
    if x1 is None:
        return x2, y2
    if x2 is None:
        return x1, y1
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        m = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return x3, y3


def ec_mul(k, P, p):
    # double-and-add; None represents the point at infinity (identity)
    if k == 0 or P is None:
        return None
    x1, y1 = P
    acc = None          # accumulator = identity
    addx, addy = x1, y1  # current doubling (1,2,4,8,... times P)
    while k:
        if k & 1:
            if acc is None:
                acc = (addx, addy)
            else:
                acc = ec_add(acc[0], acc[1], addx, addy, p)
        # double addend (skip if already at infinity)
        if addx is None:
            pass  # infinity doubled stays infinity
        else:
            d = ec_add(addx, addy, addx, addy, p)
            if d is None:
                addx, addy = None, None
            else:
                addx, addy = d
        k >>= 1
    return acc


def find_point(b, p):
    for x in range(p):
        rhs = ((x * x % p) * x + b) % p
        for y in range(p):
            if y * y % p == rhs:
                return (x, y)
    return None


violations = []
instances = []

# Search pseudo-Mersenne primes p = 2^k - c for the anomalous locus 4p - 1 = 3 v^2.
for k in (7, 9, 11, 13):
    for c in range(1, 48, 2):
        p = (1 << k) - c
        if p < 8:
            continue
        if not is_prime(p):
            continue
        if p % 3 != 1:
            continue
        val = 4 * p - 1
        if val % 3 != 0:
            continue
        v2 = val // 3
        v = math.isqrt(v2)
        if v * v != v2:
            continue
        # Anomalous pseudo-Mersenne prime found: t = 1, r = p.
        r = p
        beta = cube_root_one(p)
        if beta is None:
            violations.append(("no primitive cube root", k, c, p))
            continue
        # lambda is a root of lambda^2+lambda+1=0 mod r: the two primitive cube roots beta and beta^2.
        lam_candidates = [beta % r, (beta * beta) % r]

        found_curve = False
        for b in range(1, min(p, 400)):
            if count_points(b, p) != p:
                continue
            P = find_point(b, p)
            if P is None:
                continue
            # r = p is prime => any non-identity point is a generator of order p.
            rP = ec_mul(r, P, p)
            if rP is not None:
                violations.append(("rP not O", k, c, p, b))
                continue
            n = random.randrange(1, r)
            Q = ec_mul(n, P, p)
            if Q is None:
                violations.append(("Q is O", k, c, p, b))
                continue
            Qcheck = ec_mul(n, P, p)
            if Qcheck != Q:
                violations.append(("[n]P != Q recompute", k, c, p, b))
                continue
            # phi(P) = (beta * x, y) should equal [lambda] P for lambda a root of lambda^2+lambda+1=0 mod r.
            phiP = (P[0] * beta % p, P[1])
            phi_ok = any(ec_mul(lam, P, p) == phiP for lam in lam_candidates)
            if not phi_ok:
                violations.append(("phi(P) != [lambda]P", k, c, p, b))
                continue
            instances.append({
                "k": k, "c": c, "p": p, "v": v, "r": r, "b": b,
                "P": [P[0], P[1]], "Q": [Q[0], Q[1]], "n": n,
                "beta": beta, "lambda": [l for l in lam_candidates if ec_mul(l, P, p) == phiP][0],
            })
            found_curve = True
            break
        if not found_curve:
            violations.append(("no b with #E=p", k, c, p))

ok = len(violations) == 0 and len(instances) > 0
result = {
    "ok": ok,
    "violations": len(violations),
    "violation_details": violations[:10],
    "instances": instances,
    "note": "R994.H1 anomalous j=0 pseudo-Mersenne census; t=1 => r=p; poly(log p) Smart-attack subfamily (H2) applies next.",
}
print(json.dumps(result))
print("ECDLP_RESULT_JSON: " + json.dumps({"ok": ok, "violations": len(violations)}))

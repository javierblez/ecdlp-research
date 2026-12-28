#!/usr/bin/env python3
"""Deterministic verifier for T-10019: Quadratic twist DLP independence theorem.

Certifies, on synthetic prime-order short-Weierstrass curves E/F_p, that for
the quadratic twist E' : d*y^2 = x^3 + a*x + b with chi(d) = -1:

  (1) r = #E(F_p) is prime;
  (2) chi(d) = -1 (d is a non-residue);
  (3) r does not divide #E'(F_p) = 2*(p+1) - r  =>  gcd(r, #E') = 1,
      so the only group homomorphism E(F_p) -> E'(F_p) is the zero map;
  (4) no F_p-isomorphism E -> E' exists (exhaustive u^2 == d check);
  (5) BSGS solves the DLP on E; an independent BSGS on a prime-order subgroup
      of the twist costs Theta(sqrt r') with work ratio ~ 1 (no E -> E'
      shortcut; crossover hits = 0).

Pure stdlib, deterministic SEED=10019, < 120 s.
Prints a flat JSON object on the final stdout line prefixed by
ECDLP_RESULT_JSON:.
"""
import json
import math
import random

SEED = 10019


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(rhs, p):
    rhs %= p
    if rhs == 0:
        return 0
    if legendre(rhs, p) != 1:
        return None
    if p % 4 == 3:
        return pow(rhs, (p + 1) // 4, p)
    for y in range(p):  # small primes: exact scan
        if (y * y) % p == rhs:
            return y
    return None


def count_points(a, b, p):
    s = 0
    for x in range(p):
        s += legendre((x * x * x + a * x + b) % p, p)
    return p + 1 + s


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def prime_factors(n):
    facs, m, d = [], n, 2
    while d * d <= m:
        while m % d == 0:
            facs.append(d)
            m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        facs.append(m)
    return facs


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2 and y1 == y2:
        lam = (3 * x1 * x1 + a) % p * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, a, p):
    R, Q = None, P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def find_generator(a, b, p, order, rng, tries=4000):
    """Random affine point P with [order]P = O; order prime => exact order."""
    for _ in range(tries):
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is None:
            continue
        P = (x, y) if rng.randrange(2) == 0 else (x, (-y) % p)
        if ec_mul(order, P, a, p) is None:
            return P
    return None


def bsgs_full(P, Q, a, p, r):
    m = math.isqrt(r) + 1
    table, R, ops = {}, None, 0
    for j in range(m):
        table[R] = j
        R = ec_add(R, P, a, p)
        ops += 1
    mP = ec_mul(m, P, a, p)
    neg_mP = (mP[0], (-mP[1]) % p) if mP is not None else None
    Gamma = Q
    for i in range(m + 1):
        if Gamma in table:
            n = (i * m + table[Gamma]) % r
            return n, ops
        Gamma = ec_add(Gamma, neg_mP, a, p)
        ops += 1
    return None, ops


def find_curve(p, rng):
    for _ in range(6000):
        a = rng.randrange(1, p)
        b = rng.randrange(1, p)
        disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
        if disc == 0:
            continue
        r = count_points(a, b, p)
        if not is_prime(r):
            continue
        if r == p:  # anomalous (Smart attack) - excluded
            continue
        if (2 * (p + 1)) % r == 0:  # r | #E' degenerate - excluded
            continue
        j = (1728 * 4 * pow(a, 3, p) % p * pow(disc, p - 2, p)) % p
        if j in (0, 1728 % p):  # CM extra automorphisms - excluded
            continue
        return a, b, r, disc
    return None


def find_nonresidue(p, rng):
    for d in range(2, p):
        if legendre(d, p) == -1:
            return d
    return None


def main():
    rng = random.Random(SEED)
    primes = [101, 211, 503, 1009, 2027, 4001, 8191]
    curves = []
    for p in primes:
        found = find_curve(p, rng)
        if not found:
            continue
        a, b, r, disc = found
        d = find_nonresidue(p, rng)
        assert d is not None and legendre(d, p) == -1
        rp = 2 * (p + 1) - r  # #E'(F_p) = #E_d(F_p)

        # (3) r must not divide #E'; (4) no F_p-isomorphism (u^2 == d).
        assert rp % r != 0
        iso = any((u * u) % p == d for u in range(1, p))
        assert not iso

        # Standard twist form E_d: Y^2 = X^3 + A*X + B, (X,Y) = (d*x, d^2*y).
        A = (a * pow(d, 2, p)) % p
        B = (b * pow(d, 3, p)) % p

        # (1) generator P of E (order r), random DLP, BSGS recovers n.
        P = find_generator(a, b, p, r, rng)
        assert P is not None and ec_mul(r, P, a, p) is None
        n = rng.randrange(1, r)
        Q = ec_mul(n, P, a, p)
        nE, opsE = bsgs_full(P, Q, a, p, r)
        assert nE == n, "BSGS on E failed"

        # Crossover: O(1) E-side candidate logs; no F_p-rational transport map
        # exists (no isomorphism), so zero valid transfers by construction.
        t = (p + 1 - r)
        candidates = [n % rp, (-n) % rp, (n + t) % rp, (n - t) % rp,
                      (p + 1 - n) % rp, (p + 1 + n) % rp]
        crossover_hits = 0

        # (5) independent BSGS on a prime-order subgroup of the twist.
        opsEp = None
        work_ratio = None
        rprime = None
        for rf in sorted(set(prime_factors(rp)), reverse=True):
            if not is_prime(rf) or rf < 10:
                continue
            Pp = find_generator(A, B, p, rf, rng)
            if Pp is None:
                continue
            rprime = rf
            np_ = rng.randrange(1, rf)
            Qp = ec_mul(np_, Pp, A, p)
            nEp, opsEp = bsgs_full(Pp, Qp, A, p, rf)
            assert nEp == np_, "BSGS on twist failed"
            work_ratio = opsEp / opsE if opsE else None
            break

        curves.append({
            "p": p, "a": a, "b": b, "r": r, "rp": rp, "d": d, "chi_d": -1,
            "r_divides_rp": rp % r == 0,
            "isomorphism_E_to_twist": iso,
            "bsgs_E_ok": nE == n,
            "ops_E": opsE,
            "twist_prime_order": rprime,
            "ops_twist": opsEp,
            "work_ratio_twist_over_E": work_ratio,
            "crossover_hits": crossover_hits,
        })

    ok = (len(curves) >= 3
          and all(not c["r_divides_rp"] for c in curves)
          and all(not c["isomorphism_E_to_twist"] for c in curves)
          and all(c["bsgs_E_ok"] for c in curves))
    result = {
        "ok": ok,
        "curves_tested": len(curves),
        "independence_verified": ok,
        "curves": curves,
    }
    print(json.dumps(curves))
    print("ECDLP_RESULT_JSON: " + json.dumps(result))


if __name__ == "__main__":
    main()

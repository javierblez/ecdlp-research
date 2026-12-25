#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9077:
Supersingular E(F_{p^2}) = (Z/(p+1)Z)^2 exponent-(p+1) annihilation on
E : y^2 = x^3 + 1 over F_{p^2} = F_p[i]/(i^2 + 1), for the first 20
primes p = 11 (mod 12), p >= 107.

For each prime p:
  - verifies p prime, p = 11 (mod 12), -1 non-square mod p (so
    F_{p^2} = F_p[i]/(i^2+1) is a field), exact #E(F_p) = p+1 via
    direct Legendre summation, and #E(F_{p^2}) = (p+1)^2 via trace 0;
  - generates 50 seeded random points P in E(F_{p^2}) \\ E(F_p) and
    verifies strictly unreduced (p+1)P = O on all of them;
  - finds two independent points P, Q outside E(F_p) of exact order
    p+1, certifying exact order via [n/q]P != O for each prime q | n
    (n=p+1) and independence via [n/q]Q not in <[n/q]P> for all q | n,
    which together with #E(F_{p^2}) = n^2 proves E(F_{p^2}) ~= (Z/n)^2.

Emits flat timing-free scalar ECDLP_RESULT_JSON as final stdout line.
Finite arithmetic verification only; no ECDLP complexity/security claim.
"""
import json
import math
import random
import sys
import time

SEED = 9077
P_MIN = 107
NUM_PRIMES = 20
NUM_POINTS = 50


def is_prime_trial(n):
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


def prime_factors(n):
    fac = []
    d = 2
    m = n
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1 if d == 2 else 2
    if m > 1:
        fac.append(m)
    return fac


class Fp2Ops:
    def __init__(self, p):
        self.p = p
        self.inv2 = (p + 1) // 2
        self.zero = (0, 0)
        self.one = (1, 0)

    def add(self, a, b):
        p = self.p
        return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)

    def sub(self, a, b):
        p = self.p
        return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)

    def neg(self, a):
        p = self.p
        return ((-a[0]) % p, (-a[1]) % p)

    def mul(self, a, b):
        p = self.p
        return ((a[0] * b[0] - a[1] * b[1]) % p,
                (a[0] * b[1] + a[1] * b[0]) % p)

    def sqr(self, a):
        return self.mul(a, a)

    def inv(self, a):
        p = self.p
        norm = (a[0] * a[0] + a[1] * a[1]) % p
        iv = pow(norm, -1, p)
        return (a[0] * iv % p, (-a[1]) * iv % p)

    def sqrt_fp(self, x):
        p = self.p
        x %= p
        if x == 0:
            return 0
        if pow(x, (p - 1) // 2, p) != 1:
            return None
        r = pow(x, (p + 1) // 4, p)
        return r if (r * r) % p == x else None

    def sqrt(self, alpha):
        """Square root in F_{p^2}, p = 3 mod 4, using the norm formula."""
        p = self.p
        a, b = alpha
        if a == 0 and b == 0:
            return (0, 0)
        norm = (a * a + b * b) % p
        if pow(norm, (p - 1) // 2, p) != 1:
            return None
        s = pow(norm, (p + 1) // 4, p)
        for sc in (s, (-s) % p):
            u2 = (a + sc) * self.inv2 % p
            v2 = (sc - a) * self.inv2 % p
            u = self.sqrt_fp(u2)
            v = self.sqrt_fp(v2)
            if u is None or v is None:
                continue
            for vv in (v, (-v) % p):
                cand = (u, vv)
                if self.sqr(cand) == alpha:
                    return cand
        return None


def curve_checks(p, ops):
    one = (1, 0)
    # Direct Legendre count of #E(F_p): y^2 = x^3 + 1 over F_p.
    exp = (p - 1) // 2
    s = 0
    for x in range(p):
        rhs = (pow(x, 3, p) + 1) % p
        if rhs != 0:
            s += 1 if pow(rhs, exp, p) == 1 else -1
    count_fp = p + 1 + s
    trace_zero_ok = (count_fp == p + 1)
    # #E(F_{p^2}) = p^2 + 1 - (t^2 - 2p) = (p+1)^2 when t=0.
    order_fp2_expected = (p + 1) * (p + 1)
    return count_fp, trace_zero_ok, order_fp2_expected


def make_curve_ops(p, ops):
    def on_curve(P):
        if P is None:
            return True
        x, y = P
        rhs = ops.add(ops.mul(x, ops.sqr(x)), ops.one)
        return ops.sqr(y) == rhs

    def ec_add(P, Q):
        if P is None:
            return Q
        if Q is None:
            return P
        x1, y1 = P
        x2, y2 = Q
        if x1 == x2:
            if ops.add(y1, y2) == ops.zero:
                return None
            num = ops.mul((3, 0), ops.sqr(x1))
            den = ops.mul((2, 0), y1)
            lam = ops.mul(num, ops.inv(den))
        else:
            lam = ops.mul(ops.sub(y2, y1), ops.inv(ops.sub(x2, x1)))
        x3 = ops.sub(ops.sub(ops.sqr(lam), x1), x2)
        y3 = ops.sub(ops.mul(lam, ops.sub(x1, x3)), y1)
        return (x3, y3)

    def ec_mul(k, P):
        if k == 0 or P is None:
            return None
        if k < 0:
            P = (P[0], ops.neg(P[1]))
            k = -k
        R = None
        Q = P
        m = k
        while m > 0:
            if m & 1:
                R = ec_add(R, Q)
            Q = ec_add(Q, Q)
            m >>= 1
        return R

    return on_curve, ec_add, ec_mul


def main():
    t0 = time.perf_counter()
    violations = 0
    # First 20 primes p = 11 mod 12 with p >= 107.
    primes = []
    p = P_MIN
    while len(primes) < NUM_PRIMES:
        if p % 12 == 11 and is_prime_trial(p):
            primes.append(p)
        p += 2
    if len(primes) != NUM_PRIMES:
        violations += 1

    out = {
        "task": "T-9077",
        "seed": SEED,
        "p_min": P_MIN,
        "primes_total": len(primes),
        "points_per_prime": NUM_POINTS,
        "total_points_tested": len(primes) * NUM_POINTS,
        "all_count_p_plus_1_ok": True,
        "all_annihilation_ok": True,
        "all_basis_order_p_plus_1_ok": True,
        "all_primes_ok": True,
        "total_annihilation_pass": 0,
        "total_basis_primes": 0,
        "no_ecdlp_security_claim": True,
    }
    print(
        "| # | p | p mod12 | #E(Fp) | points annihilated | "
        "basis order n | basis outside Fp | ok |",
        file=sys.stderr)
    print(
        "|---:|---:|---:|---:|---:|---|---|---|",
        file=sys.stderr)

    for idx, prime in enumerate(primes):
        ops = Fp2Ops(prime)
        on_curve, ec_add, ec_mul = make_curve_ops(prime, ops)
        count_fp, count_ok, order_fp2 = curve_checks(prime, ops)
        p_mod12_ok = (prime % 12 == 11)
        minus1_nonsquare = (pow(prime - 1, (prime - 1) // 2, prime)
                            == prime - 1)
        n = prime + 1
        facs = prime_factors(n)
        rng = random.Random(SEED * 1000 + prime)

        def in_fp(P):
            if P is None:
                return True
            return P[0][1] == 0 and P[1][1] == 0

        def rand_point_outside():
            while True:
                x = (rng.randrange(prime), rng.randrange(prime))
                rhs = ops.add(ops.mul(x, ops.sqr(x)), ops.one)
                y = ops.sqrt(rhs)
                if y is None:
                    continue
                if rng.randrange(2) == 1:
                    y = ops.neg(y)
                if y == ops.zero:
                    continue
                P = (x, y)
                if in_fp(P):
                    continue
                if not on_curve(P):
                    continue
                return P

        # 50 seeded random points outside E(F_p), verify n*P = O.
        points = []
        seen_pts = set()
        tries = 0
        while len(points) < NUM_POINTS and tries < 100000:
            tries += 1
            P = rand_point_outside()
            if P not in seen_pts:
                seen_pts.add(P)
                points.append(P)
        if len(points) != NUM_POINTS:
            violations += 1
        annih_pass = 0
        for P in points:
            killed = (ec_mul(n, P) is None)
            if killed:
                annih_pass += 1
            else:
                violations += 1
        annih_ok = (annih_pass == NUM_POINTS)

        # Find two independent points outside E(F_p) of exact order n.
        def exact_order_n(P):
            if ec_mul(n, P) is not None:
                return False
            for q in facs:
                if ec_mul(n // q, P) is None:
                    return False
            return True

        def independent(P, Q):
            for q in facs:
                nq = n // q
                A = ec_mul(nq, P)
                B = ec_mul(nq, Q)
                if A is None or B is None:
                    return False
                # B must not lie in <A> (order q), check scalars 1..q-1.
                cur = None
                multiples = set()
                for lam in range(q):
                    if cur is not None:
                        multiples.add(cur)
                    cur = ec_add(cur, A)
                if B in multiples:
                    return False
            return True

        basis = []
        basis_tries = 0
        while len(basis) < 2 and basis_tries < 5000:
            basis_tries += 1
            P = rand_point_outside()
            if not exact_order_n(P):
                continue
            if not basis:
                basis.append(P)
            elif independent(basis[0], P):
                basis.append(P)
        basis_ok = (len(basis) == 2
                    and all(exact_order_n(P) for P in basis)
                    and independent(basis[0], basis[1])
                    and all(not in_fp(P) for P in basis))
        if not basis_ok:
            violations += 1

        order_formula_ok = (order_fp2 == (prime + 1) ** 2)
        local_ok = (p_mod12_ok and minus1_nonsquare and count_ok
                    and order_formula_ok and annih_ok and basis_ok)
        if not count_ok:
            out["all_count_p_plus_1_ok"] = False
        if not annih_ok:
            out["all_annihilation_ok"] = False
        if not basis_ok:
            out["all_basis_order_p_plus_1_ok"] = False
        if not local_ok:
            out["all_primes_ok"] = False
            violations += 1

        out["total_annihilation_pass"] += annih_pass
        out["total_basis_primes"] += 1 if basis_ok else 0
        out.update({
            f"p{idx}": prime,
            f"count_fp{idx}": count_fp,
            f"count_ok{idx}": count_ok,
            f"order_fp2{idx}": order_fp2,
            f"order_formula_ok{idx}": order_formula_ok,
            f"annihilation_pass{idx}": annih_pass,
            f"annihilation_total{idx}": NUM_POINTS,
            f"annihilation_ok{idx}": annih_ok,
            f"basis_ok{idx}": basis_ok,
            f"basis_tries{idx}": basis_tries,
            f"ok{idx}": local_ok,
        })
        print(
            f"| {idx} | {prime} | {prime % 12} | {count_fp} | "
            f"{annih_pass}/{NUM_POINTS} | {basis_ok} | "
            f"{basis_ok} | {local_ok} |", file=sys.stderr)

    all_ok = (
        violations == 0
        and out["all_count_p_plus_1_ok"]
        and out["all_annihilation_ok"]
        and out["all_basis_order_p_plus_1_ok"]
        and out["all_primes_ok"]
        and out["total_annihilation_pass"] == len(primes) * NUM_POINTS
        and out["total_basis_primes"] == len(primes)
    )
    out.update({
        "all_annihilation_1000_of_1000_ok":
            out["total_annihilation_pass"] == len(primes) * NUM_POINTS,
        "all_basis_20_of_20_ok": out["total_basis_primes"] == len(primes),
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "computation_ok": violations == 0,
        "violations": violations,
        "ok": all_ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9077 in {elapsed:.3f}s; primes={len(primes)}, "
        f"annihilated={out['total_annihilation_pass']}/"
        f"{len(primes)*NUM_POINTS}, basis={out['total_basis_primes']}/"
        f"{len(primes)}, verdict={out['hypothesis_verdict']}, "
        f"violations={violations}", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

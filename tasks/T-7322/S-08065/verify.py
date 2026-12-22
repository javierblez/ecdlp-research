#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for the degree-3 norm-one torus (T-7322).

For every prime r in [5, 211] (45 primes) we:
  1. construct F_{r^3} = F_r[x]/(x^3 + A*x + B) from the first deterministic
     monic cubic with no root in F_r (hence irreducible);
  2. factor N = Phi_3(r) = r^2 + r + 1 into prime powers;
  3. find a certified generator zeta of the norm-one subgroup
     T_3 = {z in F_{r^3}^* : z^N = 1} by checking zeta^N = 1 and
     zeta^(N/q) != 1 for every prime q | N;
  4. for every n in F_r compute alpha(n) = (n + beta)/(n + beta^r),
     verify alpha(n)^N = 1, alpha(n) != 0, injectivity on all r values,
     and exact recovery n = (beta - alpha(n)*beta^r)/(alpha(n) - 1);
  5. report the exact multiplicative-order distribution of alpha(n) in T_3.

The script prints a human-readable table followed by a single compact JSON
object on the final stdout line. It exits nonzero if any check fails.
"""
import json
import sys
import time


def sieve(limit):
    is_p = bytearray(b"\x01") * (limit + 1)
    is_p[0:2] = b"\x00\x00"
    i = 2
    while i * i <= limit:
        if is_p[i]:
            is_p[i * i:limit + 1:i] = b"\x00" * (((limit - i * i) // i) + 1)
        i += 1
    return [i for i in range(limit + 1) if is_p[i]]


def factorize(n):
    """Return dict {prime: exponent} by exact trial division."""
    out = {}
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out[d] = e
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


class CubicField:
    """F_r[x]/(x^3 + A*x + B), represented as triples (c0,c1,c2)."""

    def __init__(self, r):
        self.r = r
        A, B = None, None
        found = False
        # Deterministic search for a monic cubic with no root in F_r.
        for cand_A in range(r):
            for cand_B in range(1, r):
                ok = True
                for x in range(r):
                    if (x * x * x + cand_A * x + cand_B) % r == 0:
                        ok = False
                        break
                if ok:
                    A, B = cand_A, cand_B
                    found = True
                    break
            if found:
                break
        if not found:
            raise RuntimeError("no irreducible cubic found for r=%d" % r)
        self.A = A
        self.B = B
        self.zero = (0, 0, 0)
        self.one = (1, 0, 0)
        self.beta = (0, 1, 0)

    def scalar(self, c):
        return (c % self.r, 0, 0)

    def add(self, u, v):
        r = self.r
        return ((u[0] + v[0]) % r, (u[1] + v[1]) % r, (u[2] + v[2]) % r)

    def sub(self, u, v):
        r = self.r
        return ((u[0] - v[0]) % r, (u[1] - v[1]) % r, (u[2] - v[2]) % r)

    def mul(self, u, v):
        r, A, B = self.r, self.A, self.B
        u0, u1, u2 = u
        v0, v1, v2 = v
        d0 = u0 * v0
        d1 = u0 * v1 + u1 * v0
        d2 = u0 * v2 + u1 * v1 + u2 * v0
        d3 = u1 * v2 + u2 * v1
        d4 = u2 * v2
        c0 = d0 - B * d3
        c1 = d1 - A * d3 - B * d4
        c2 = d2 - A * d4
        return (c0 % r, c1 % r, c2 % r)

    def pow(self, u, e):
        result = self.one
        base = u
        while e > 0:
            if e & 1:
                result = self.mul(result, base)
            e >>= 1
            if e:
                base = self.mul(base, base)
        return result

    def inv(self, u):
        if u == self.zero:
            raise ZeroDivisionError("inverse of zero in F_{r^3}")
        return self.pow(u, self.r ** 3 - 2)

    def is_base(self, u):
        return u[1] == 0 and u[2] == 0

    def format_poly(self):
        return "x^3 + %d*x + %d" % (self.A, self.B)


def find_zeta(F, N, prime_divs, r):
    """Find deterministic certified generator zeta of the order-N subgroup."""
    tried = 0
    # Candidate z = a + beta, a in F_r; project to T_3 by z^(r-1).
    candidates = []
    for a in range(r):
        candidates.append((a % r, 1, 0))
    # Deterministic fallback through monic quadratic/constant patterns.
    for c0 in range(1, r):
        for c1 in range(r):
            candidates.append((c0, c1, 1))
    for z in candidates:
        if z == F.zero:
            continue
        tried += 1
        w = F.pow(z, r - 1)  # order divides (r^3-1)/(r-1) = N
        if F.pow(w, N) != F.one:
            continue
        if any(F.pow(w, N // q) == F.one for q in prime_divs):
            continue
        return w, tried, z
    raise RuntimeError("failed to find a certified T_3 generator")


def exact_order_power(F, alpha, N, prime_divs):
    """Exact multiplicative order of alpha, given alpha^N = 1."""
    d = N
    for q in prime_divs:
        while d % q == 0 and F.pow(alpha, d // q) == F.one:
            d //= q
    return d


def verify_prime(r):
    N = r * r + r + 1
    fac = factorize(N)
    distinct = sorted(fac)
    F = CubicField(r)

    # Basic field sanity: irreducible means no root, and beta^3 = -A beta - B.
    beta = F.beta
    beta_r = F.pow(beta, r)
    beta_r2 = F.pow(beta_r, r)
    beta_r3 = F.pow(beta_r2, r)
    if beta_r3 != beta:
        raise AssertionError("Frobenius cube not identity")
    if beta_r == beta or beta_r2 == beta or beta_r2 == beta_r:
        raise AssertionError("beta does not have degree 3 over F_r")

    zeta, zeta_tries, zeta_source = find_zeta(F, N, distinct, r)
    if F.pow(zeta, N) != F.one:
        raise AssertionError("zeta^N != 1")
    for q in distinct:
        if F.pow(zeta, N // q) == F.one:
            raise AssertionError("zeta not exact order N: q=%d" % q)

    alphas = []
    order_hist = {}
    full_order = 0
    nhalf_ok = 0
    for n in range(r):
        n_elem = F.scalar(n)
        num = F.add(n_elem, beta)
        den = F.add(n_elem, beta_r)
        if num == F.zero or den == F.zero:
            raise AssertionError("zero numerator or denominator at n=%d r=%d" % (n, r))
        alpha = F.mul(num, F.inv(den))

        # Parameterization hypotheses and norm-one property.
        if alpha == F.zero:
            raise AssertionError("alpha(n)=0 at n=%d r=%d" % (n, r))
        if F.mul(alpha, den) != num:
            raise AssertionError("defining equation failed at n=%d r=%d" % (n, r))
        if F.pow(alpha, N) != F.one:
            raise AssertionError("alpha(n)^N != 1 at n=%d r=%d" % (n, r))
        if alpha == F.one:
            raise AssertionError("alpha(n)=1 at n=%d r=%d" % (n, r))

        # Field rational-inverse identity and exact recovery of n.
        rhs = F.sub(beta, F.mul(alpha, beta_r))
        lhs = F.mul(n_elem, F.sub(alpha, F.one))
        if lhs != rhs:
            raise AssertionError("rational-inverse identity failed n=%d r=%d" % (n, r))
        inv_am1 = F.inv(F.sub(alpha, F.one))
        n_rec = F.mul(rhs, inv_am1)
        if n_rec != n_elem or not F.is_base(n_rec):
            raise AssertionError("recovery failed n=%d r=%d" % (n, r))

        # Order statistics inside T_3.
        ord_alpha = exact_order_power(F, alpha, N, distinct)
        if N % ord_alpha != 0:
            raise AssertionError("order does not divide N")
        if F.pow(alpha, ord_alpha) != F.one:
            raise AssertionError("order check failed")
        if ord_alpha == N:
            full_order += 1
        order_hist[ord_alpha] = order_hist.get(ord_alpha, 0) + 1
        alphas.append(alpha)
        nhalf_ok += 1

    if len(set(alphas)) != r:
        raise AssertionError("alpha map not injective for r=%d" % r)
    if sum(order_hist.values()) != r:
        raise AssertionError("order histogram does not sum to r")
    if full_order <= 0:
        raise AssertionError("no full-order alpha values for r=%d" % r)

    return {
        "r": r,
        "cubic": F.format_poly(),
        "N": N,
        "factorization": {str(q): fac[q] for q in distinct},
        "zeta_tries": zeta_tries,
        "injective": True,
        "recovered": r,
        "full_order_count": full_order,
        "distinct_orders": len(order_hist),
        "min_order": min(order_hist),
        "max_order": max(order_hist),
        "order_distribution": {str(k): order_hist[k] for k in sorted(order_hist)},
    }


def main():
    t0 = time.time()
    primes = [p for p in sieve(211) if p >= 5]
    results = []
    try:
        for r in primes:
            results.append(verify_prime(r))
    except Exception as e:
        print("FAILURE: %s" % e)
        print(json.dumps({"ok": False, "failure": str(e)}, sort_keys=True))
        return 1

    print("T-7322 degree-3 norm-one torus verification table")
    print("primes tested: %d (r from %d to %d)" % (len(primes), primes[0], primes[-1]))
    print("%4s %-20s %6s %4s %4s %5s %5s %5s %4s" % (
        "r", "cubic over F_r", "N", "fac#", "gen", "full", "dord", "minO", "rec"))
    for res in results:
        print("%4d %-20s %6d %4d %4d %5d %5d %5d %4d" % (
            res["r"], res["cubic"], res["N"],
            len(res["factorization"]), res["zeta_tries"],
            res["full_order_count"], res["distinct_orders"],
            res["min_order"], res["recovered"]))
    elapsed = time.time() - t0
    total_vals = sum(res["r"] for res in results)
    total_full = sum(res["full_order_count"] for res in results)
    print("exact-order distribution of alpha(n) inside T_3 (order:count):")
    for res in results:
        dist = " ".join("%s:%d" % (k, res["order_distribution"][k])
                        for k in sorted(res["order_distribution"], key=int))
        print("  r=%d N=%d full=%d | %s" % (
            res["r"], res["N"], res["full_order_count"], dist))
    print("aggregate: %d primes, %d alpha values, %d full-order values, %.2fs" % (
        len(results), total_vals, total_full, elapsed))
    print("all checks passed: irreducibility, zeta exact order N, norm-one, "
          "injectivity, exact inverse recovery")
    print(json.dumps({"ok": True}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())

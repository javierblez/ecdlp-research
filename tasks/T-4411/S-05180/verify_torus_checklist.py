#!/usr/bin/env python3
"""Pure-stdlib verifier for the Checklist-3 norm-1 torus/Dickson layer.

For eight small odd primes p and every divisor d | p + 1, builds the quadratic
extension F_{p^2} = F_p[sqrt(ns)] with nonsquare ns, enumerates the norm-1
torus, finds a norm-1 element of exact order d, and checks:

  * |norm-1 torus| = p + 1;
  * Dickson trace D_d(u + u^-1) = 2 and distinct trace-image cardinality
    d/2 + 1 for the order-d subgroup;
  * exact base-field root count of D_d(x) = 2 is d/2 + 1;
  * prime-factor list product and iterated-power PKM chain termination with
    exact root set cardinality d;
  * all certificate structure fields (odd p, positive divisor, d | p + 1,
    prime factors, factor product).
"""

from __future__ import annotations

import json
import time

PRIMES = [5, 7, 11, 13, 17, 19, 23, 29]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor_primes(n: int) -> list[int]:
    out = []
    d = 2
    m = n
    while d * d <= m:
        while m % d == 0:
            out.append(d)
            m //= d
        d += 1
    if m > 1:
        out.append(m)
    assert all(is_prime(q) for q in out)
    prod = 1
    for q in out:
        prod *= q
    assert prod == n
    return out


def divisors(n: int) -> list[int]:
    return [d for d in range(1, n + 1) if n % d == 0]


def nonsquare(p: int) -> int:
    for ns in range(2, p):
        if pow(ns, (p - 1) // 2, p) == p - 1:
            return ns
    raise AssertionError("no nonsquare")


def mul(a, b, p: int, ns: int):
    x1, y1 = a
    x2, y2 = b
    return ((x1 * x2 + ns * y1 * y2) % p,
            (x1 * y2 + y1 * x2) % p)


def inv_norm1(a, p: int):
    # For norm(a) = 1, inverse is the conjugate (x, -y).
    x, y = a
    return (x, (-y) % p)


def pow_ext(a, e: int, p: int, ns: int):
    out = (1, 0)
    base = a
    while e:
        if e & 1:
            out = mul(out, base, p, ns)
        base = mul(base, base, p, ns)
        e >>= 1
    return out


def norm(a, p: int, ns: int) -> int:
    x, y = a
    return (x * x - ns * y * y) % p


def dickson_mod(d: int, x: int, p: int) -> int:
    if d == 0:
        return 2 % p
    if d == 1:
        return x % p
    dm1, dcur = 2 % p, x % p
    for _ in range(2, d + 1):
        dm1, dcur = dcur, (x * dcur - dm1) % p
    return dcur


def iter_pow_chain(factors: list[int], x, p: int, ns: int):
    y = x
    for q in factors:
        y = pow_ext(y, q, p, ns)
    return y


def check_prime(p: int) -> int:
    assert is_prime(p) and p != 2
    ns = nonsquare(p)
    norm1 = [(a, b) for a in range(p) for b in range(p)
             if norm((a, b), p, ns) == 1]
    assert len(norm1) == p + 1

    cases = 0
    for d in divisors(p + 1):
        # Certificate fields: d > 0, d | p + 1, factor list primes/product.
        assert d > 0 and (p + 1) % d == 0
        qs = factor_primes(d)
        assert all(is_prime(q) for q in qs)

        # Find norm-1 element of exact order d.
        u = None
        for cand in norm1:
            if pow_ext(cand, d, p, ns) != (1, 0):
                continue
            exact = True
            for e in divisors(d):
                if e < d and pow_ext(cand, e, p, ns) == (1, 0):
                    exact = False
                    break
            if exact:
                u = cand
                break
        assert u is not None

        subgroup = [pow_ext(u, k, p, ns) for k in range(d)]
        assert len(set(subgroup)) == d
        traces = set()
        for x in subgroup:
            assert norm(x, p, ns) == 1
            xi = inv_norm1(x, p)
            t = ((x[0] + xi[0]) % p, (x[1] + xi[1]) % p)
            assert t[1] == 0
            c = t[0]
            traces.add(c)
            assert dickson_mod(d, c, p) == 2
        assert len(traces) == d // 2 + 1

        roots = [c for c in range(p) if dickson_mod(d, c, p) == 2]
        assert len(roots) == d // 2 + 1
        assert set(roots) == traces

        # Smooth-divisor PKM chain: iterated powers along factors kill the
        # order-d subgroup identically, giving exact root-set cardinality d.
        assert all(iter_pow_chain(qs, x, p, ns) == (1, 0) for x in subgroup)
        assert len(subgroup) == d
        cases += 1
    return cases


def main() -> None:
    t0 = time.time()
    cases = 0
    for p in PRIMES:
        cases += check_prime(p)
    assert time.time() - t0 < 10.0
    result = {
        "ok": True,
        "primes": len(PRIMES),
        "divisor_cases": cases,
        "root_count_matches": cases,
        "chain_checks": cases,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

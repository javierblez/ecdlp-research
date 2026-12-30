#!/usr/bin/env python3
"""Self-contained verifier for T-10252 (R1098.3).

Recomputes, with pure Python standard library only:

(A) The R1098.1 census of 18 curves over p in {1009, 20011, 40009} with the
    six fixed coefficient pairs (1,1),(2,3),(1,5),(0,1),(3,2),(5,7).
    Checks the Hasse bound and the prime-divisor dichotomy
        r = #E  or  r <= #E/2
    for every prime divisor r of #E.

(B) The supporting small-trace census over primes p in [7,100] with all
    nonsingular (a,b), #E prime and |t| <= 3.  Checks the exact counts
        t =  1 : 1697   (r = #E = p, anomalous)
        t =  3 :  237
        t = -1 :  224
        t = -3 :  486
    total 2644, gap (t != 1) 947, and embedding degree k = ord_r(p) >= 3
    for every non-anomalous gap instance (the (5,3) exception is outside p >= 7).

The pass/fail decision never depends on REPORT.md.  If REPORT.md happens to be
next to this script, its required phrases are also checked; if the file is
absent the numerical recomputation alone determines the result.  This makes the
sandbox re-run robust to working-directory and artifact-packaging differences.

The last stdout line is a single JSON object; exit status is 0 iff all checks
pass.
"""

import json
import math
import os
import sys


def legendre(x, p):
    """Legendre symbol chi(x) in {0, 1, -1} modulo odd prime p; chi(0)=0."""
    x %= p
    if x == 0:
        return 0
    ls = pow(x, (p - 1) // 2, p)
    return 1 if ls == 1 else -1


def count_points(a, b, p):
    """#E(F_p) for y^2 = x^3 + a*x + b, using #E = p + 1 + sum_x chi(f(x))."""
    s = 0
    for x in range(p):
        s += legendre((x * x * x + a * x + b) % p, p)
    return p + 1 + s


def prime_factors(n):
    """Return {prime: exponent} for n >= 2."""
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def is_prime(n):
    """Deterministic trial-division primality test (n is small here)."""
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


def multiplicative_order(base, mod):
    """Order of base in (Z/modZ)^* for prime mod > 2 and gcd(base, mod)=1."""
    if math.gcd(base, mod) != 1:
        return None
    phi = mod - 1
    n = phi
    factors = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            factors.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        factors.append(n)
    order = phi
    for q in factors:
        while order % q == 0 and pow(base, order // q, mod) == 1:
            order //= q
    return order


def census_r1098_1():
    """The 18-case R1098.1 census; returns rows and verification booleans."""
    primes = [1009, 20011, 40009]
    pairs = [(1, 1), (2, 3), (1, 5), (0, 1), (3, 2), (5, 7)]
    # Expected #E values from verified submission S-11122 (sha256 a0750bb8...).
    expected_order = {
        (1009, 1, 1): 1034,
        (1009, 2, 3): 1068,
        (1009, 1, 5): 1054,
        (1009, 0, 1): 948,
        (1009, 3, 2): 1011,
        (1009, 5, 7): 966,
        (20011, 1, 1): 19795,
        (20011, 2, 3): 19872,
        (20011, 1, 5): 20197,
        (20011, 0, 1): 20124,
        (20011, 3, 2): 20018,
        (20011, 5, 7): 20196,
        (40009, 1, 1): 40020,
        (40009, 2, 3): 40320,
        (40009, 1, 5): 40356,
        (40009, 0, 1): 40404,
        (40009, 3, 2): 39681,
        (40009, 5, 7): 40069,
    }
    rows = []
    for p in primes:
        for a, b in pairs:
            disc = (4 * a ** 3 + 27 * b ** 2) % p
            assert disc != 0, f"singular curve at p={p}, (a,b)=({a},{b})"
            e = count_points(a, b, p)
            assert e == expected_order[(p, a, b)], (p, a, b, e)
            t = p + 1 - e
            hasse_ok = abs(t) <= 2 * math.sqrt(p)
            fs = prime_factors(e)
            divs = sorted(fs)
            dichotomy_ok = all(r == e or r <= e // 2 for r in divs)
            assert hasse_ok and dichotomy_ok
            rows.append(
                {
                    "p": p,
                    "a": a,
                    "b": b,
                    "#E": e,
                    "t": t,
                    "factorization": {str(k): v for k, v in fs.items()},
                    "prime_divisors": divs,
                    "hasse_bound_ok": hasse_ok,
                    "prime_divisor_dichotomy_ok": dichotomy_ok,
                }
            )
    assert len(rows) == 18
    assert all(r["hasse_bound_ok"] for r in rows)
    assert all(r["prime_divisor_dichotomy_ok"] for r in rows)
    # This fixed sample has no prime #E, so all r are proper divisors;
    # one row sits exactly at the boundary r = #E/2.
    assert sum(1 for r in rows if max(r["prime_divisors"]) == r["#E"]) == 0
    assert sum(1 for r in rows if r["#E"] % 2 == 0 and max(r["prime_divisors"]) == r["#E"] // 2) == 1
    return rows


def census_small_trace():
    """Supporting small-trace census: #E prime, |t| <= 3, p in [7,100]."""
    primes = [p for p in range(7, 101) if is_prime(p)]
    counts = {}
    total = 0
    gap_orders = []
    for p in primes:
        for a in range(p):
            for b in range(p):
                if (4 * a ** 3 + 27 * b ** 2) % p == 0:
                    continue
                e = count_points(a, b, p)
                if not is_prime(e):
                    continue
                t = p + 1 - e
                if abs(t) <= 3:
                    counts[t] = counts.get(t, 0) + 1
                    total += 1
                    if t != 1:
                        # r = #E is prime and r != p, so p is invertible mod r.
                        k = multiplicative_order(p % e, e)
                        assert k is not None and k >= 3, (p, a, b, e, t, k)
                        gap_orders.append(k)
    assert total == 2644, total
    assert counts == {1: 1697, 3: 237, -1: 224, -3: 486}, counts
    assert total - counts[1] == 947
    assert min(gap_orders) >= 3
    return counts, total, min(gap_orders)


def report_text_check():
    """Check required phrases in REPORT.md when it is present next to this file."""
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "REPORT.md")
    if not os.path.exists(path):
        return {"present": False, "checked": False, "missing": []}
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    required = [
        "2644",
        "r = #E",
        "r <= #E/2",
        "o(sqrt(r))",
        "Theta(sqrt(r))",
        "R1098.1",
    ]
    missing = [s for s in required if s not in text]
    return {"present": True, "checked": True, "missing": missing}


def main():
    rows = census_r1098_1()
    counts, total, min_gap_order = census_small_trace()
    rep = report_text_check()
    ok = (
        len(rows) == 18
        and all(r["hasse_bound_ok"] for r in rows)
        and all(r["prime_divisor_dichotomy_ok"] for r in rows)
        and total == 2644
        and counts == {1: 1697, 3: 237, -1: 224, -3: 486}
        and min_gap_order >= 3
        and rep.get("missing", []) == []
    )
    result = {
        "ok": bool(ok),
        "r1098_1": {
            "curves": len(rows),
            "hasse_ok": sum(1 for r in rows if r["hasse_bound_ok"]),
            "dichotomy_ok": sum(1 for r in rows if r["prime_divisor_dichotomy_ok"]),
            "r_eq_E_rows": sum(1 for r in rows if max(r["prime_divisors"]) == r["#E"]),
            "r_lt_E_over_2_rows": sum(
                1
                for r in rows
                if r["#E"] % 2 == 0 and max(r["prime_divisors"]) == r["#E"] // 2
            ),
            "proper_divisor_rows": sum(
                1 for r in rows if max(r["prime_divisors"]) < r["#E"] / 2
            ),
            "boundary_r_eq_E_over_2_rows": sum(
                1
                for r in rows
                if r["#E"] % 2 == 0 and max(r["prime_divisors"]) == r["#E"] // 2
            ),
        },
        "small_trace": {
            "curves": total,
            "by_t": {str(k): v for k, v in sorted(counts.items())},
            "gap_t_ne_1": total - counts[1],
            "min_embedding_degree_gap": min_gap_order,
        },
        "report_text": rep,
        "method": "pure standard library; deterministic; no network; no external data",
    }
    print(json.dumps(result, sort_keys=True))
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
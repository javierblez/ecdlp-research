#!/usr/bin/env python3
"""
Fresh deterministic verifier/census for T-10179.

Claim checked:
  Let p be prime, E: y^2 = x^3 + b over F_p with b != 0, and let
  r = #E(F_p) be an odd prime > 3.  If r > 2*sqrt(p) + 2, then the
  embedding degree k = ord_r(p) is neither 1 nor 2.

The census enumerates every j=0 isomorphism class (sextic twist class)
over F_p for all primes 5 <= p <= PMAX, computes #E exactly by a
Legendre-sum point count, keeps curves whose order r is an odd prime
with r != p (so k = ord_r(p) is defined), and records every case with
k <= 2.  It also verifies the size hypothesis r > 2*sqrt(p)+2 and the
Hasse inequalities |t| < r, |t-2| < r for all p >= 17 records.

Pure standard library; deterministic; no network; no untrusted code.
"""

import argparse
import json
import math
import sys


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a % n == 0:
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


def prime_factors(n: int):
    fs = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.append(d)
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        fs.append(n)
    return fs


def primitive_root(p: int) -> int:
    if p == 2:
        return 1
    fs = prime_factors(p - 1)
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
    raise RuntimeError("no primitive root found")


def order_mod(p: int, r: int) -> int:
    """ord_r(p) for prime r not dividing p."""
    k = r - 1
    for q in prime_factors(k):
        while k % q == 0 and pow(p, k // q, r) == 1:
            k //= q
    return k


def count_curve(p: int, b: int) -> int:
    """#E(F_p) for E: y^2 = x^3 + b, via p+1+sum_x chi(x^3+b)."""
    total = p + 1
    half = (p - 1) // 2
    for x in range(p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            continue
        ls = pow(rhs, half, p)
        if ls == 1:
            total += 1
        elif ls == p - 1:
            total -= 1
    return total


def census(pmax: int, include_r3: bool = False):
    records = []
    edge_r3 = []
    for p in range(5, pmax + 1):
        if not is_prime(p):
            continue
        g = primitive_root(p)
        d = math.gcd(6, p - 1)  # |F_p^* / (F_p^*)^6|
        reps = [pow(g, i, p) for i in range(d)]
        for b in reps:
            r = count_curve(p, b)
            if not is_prime(r) or r == p:
                continue
            if r <= 3 and not include_r3:
                # Record the r=3 edge case separately; it is excluded by r > 3.
                if r == 3:
                    edge_r3.append(dict(p=p, b=b, r=r, t=p + 1 - r, k=order_mod(p, r)))
                continue
            t = p + 1 - r
            k = order_mod(p, r)
            records.append(dict(p=p, b=b, r=r, t=t, k=k))
    return records, edge_r3


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--max", type=int, default=5000, dest="pmax")
    args = ap.parse_args()
    pmax = args.pmax

    records, edge_r3 = census(pmax, include_r3=False)

    exceptions = [x for x in records if x["k"] <= 2]
    small = [x for x in records if x["k"] <= 12]

    # Hasse / size-hypothesis audit for every record with p >= 17.
    size_violations = []
    hasse_violations = []
    for x in records:
        if x["p"] < 17:
            continue
        # Exact integer form of r > 2*sqrt(p) + 2, since r > 2.
        if not ((x["r"] - 2) ** 2 > 4 * x["p"]):
            size_violations.append(x)
        if not (abs(x["t"]) < x["r"]):
            hasse_violations.append(dict(x=x, which="abs_t_lt_r"))
        if not (abs(x["t"] - 2) < x["r"]):
            hasse_violations.append(dict(x=x, which="abs_t_minus_2_lt_r"))

    # The p=13 exception is expected to fail the strict size bound and |t|<r.
    p13 = [x for x in exceptions if x["p"] == 13]
    expected_exception = dict(p=13, b=6, r=7, t=7, k=2)
    exception_ok = len(exceptions) == 1 and exceptions[0] == expected_exception

    # Distribution of small k (r > 3, r != p).
    dist = {}
    for x in small:
        dist[str(x["k"])] = dist.get(str(x["k"]), 0) + 1

    result = {
        "ok": bool(exception_ok and not size_violations and not hasse_violations),
        "task": "T-10179",
        "pmax": pmax,
        "hypothesis": "p prime, E: y^2=x^3+b over F_p, b!=0, r=#E(F_p) an odd prime >3, r > 2*sqrt(p)+2  =>  k=ord_r(p) not in {1,2}",
        "prime_order_curves_r_gt_3": len(records),
        "exceptions_k_le_2": exceptions,
        "expected_single_exception": expected_exception,
        "exception_ok": exception_ok,
        "edge_case_r_eq_3": edge_r3,
        "small_k_le_12_records": small,
        "small_k_distribution": dict(sorted(dist.items(), key=lambda kv: int(kv[0]))),
        "size_bound_violations_p_ge_17": size_violations,
        "hasse_violations_p_ge_17": hasse_violations,
        "census_note": "All sextic twist classes g^i, i=0..gcd(6,p-1)-1; r!=p so k=ord_r(p) is defined; r=3 excluded from the main list and shown separately.",
    }
    print(json.dumps(result, sort_keys=True))
    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())

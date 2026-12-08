"""Verify curve-order certificates from exact point orders on a curve and its twist.

Run without arguments for deterministic regressions, or pass --input certificate.json.
Infinity is JSON null. A factorization is a list of [prime, positive exponent] pairs.
Coefficients and finite point coordinates are integers interpreted modulo p.
Primality tests use exact trial division, intended for small certificates.
"""

import argparse
import json
from math import gcd, isqrt, lcm


class InvalidInput(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise InvalidInput(message)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def is_prime(n):
    if type(n) is not int or n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n) + 1, 2))


def pair(value, label):
    require(isinstance(value, (tuple, list)) and len(value) == 2, f"{label}: expected a pair")
    require(all(type(x) is int for x in value), f"{label}: both entries must be integers")
    return tuple(value)


def order_candidates(p, L, M):
    """CRT layer only. L divides N; M divides 2*(p+1)-N. No witness is asserted here."""
    require(is_prime(p) and p > 3, "p must be prime and greater than three")
    require(type(L) is int and L > 0 and type(M) is int and M > 0, "L and M must be positive")
    radius = isqrt(4 * p)
    lo, hi = p + 1 - radius, p + 1 + radius
    twist_sum = 2 * (p + 1)
    common = gcd(L, M)
    period = lcm(L, M)
    result = {"L": L, "M": M, "lo": lo, "hi": hi, "period": period}
    if twist_sum % common:
        return dict(result, status="none", count=0, reason="incompatible_congruences")

    reduced_modulus = M // common
    multiplier = 0 if reduced_modulus == 1 else (
        (twist_sum // common) * pow(L // common, -1, reduced_modulus) % reduced_modulus
    )
    residue = (L * multiplier) % period
    first = lo + (residue - lo) % period
    result["residue"] = residue
    if first > hi:
        return dict(result, status="none", count=0, reason="outside_hasse_interval")
    count = 1 + (hi - first) // period
    result.update(count=count, first=first, last=first + (count - 1) * period)
    if count > 1:
        return dict(result, status="ambiguous")
    return dict(result, status="unique", curve_order=first, twist_order=twist_sum - first,
                trace=p + 1 - first)


def on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y*y - x*x*x - a*x - b) % p == 0


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x, y = P
    u, v = Q
    if x == u:
        if (y + v) % p == 0:
            return None
        numerator, denominator = 3*x*x + a, 2*y
    else:
        numerator, denominator = v - y, u - x
    slope = (numerator * pow(denominator, -1, p)) % p
    X = (slope*slope - x - u) % p
    return X, (slope*(x-X) - y) % p


def times(n, P, p, a):
    acc = None
    while n:
        if n & 1:
            acc = add(acc, P, p, a)
        P = add(P, P, p, a)
        n //= 2
    return acc


def check_factors(n, factors):
    require(type(n) is int and n >= 1, "claimed order must be a positive integer")
    require(isinstance(factors, (list, tuple)), "expected a factorization list")
    primes, remaining = set(), n
    for entry in factors:
        q, exponent = pair(entry, "factor")
        require(2 <= q <= n and q not in primes and is_prime(q), "invalid or repeated prime factor")
        require(exponent > 0, "factor exponent must be positive")
        primes.add(q)
        for _ in range(exponent):
            require(remaining % q == 0, "factorization does not match claimed order")
            remaining //= q
    require(remaining == 1, "incomplete factorization")
    return primes


def witness_lcm(witnesses, p, a, b):
    require(isinstance(witnesses, (list, tuple)), "expected a witness list")
    L = 1
    for w in witnesses:
        require(isinstance(w, dict), "expected a witness object")
        P, n, factors = w["point"], w["order"], w["factors"]
        if P is not None:
            x, y = pair(P, "point")
            P = x % p, y % p
        require(on_curve(P, p, a, b), "witness point is off its supplied curve")
        prime_factors = check_factors(n, factors)
        require(times(n, P, p, a) is None, "claimed order does not annihilate the point")
        for q in prime_factors:
            require(times(n // q, P, p, a) is not None, "claimed order overstates the point order")
        L = lcm(L, n)
    return L


def verify(certificate):
    try:
        require(isinstance(certificate, dict), "expected a certificate object")
        p, d = certificate["p"], certificate["d"]
        require(is_prime(p) and p > 3, "p must be prime and greater than three")
        require(type(d) is int and pow(d, (p-1)//2, p) == p-1, "d must be a nonzero nonsquare")
        a, b = (v % p for v in pair(certificate["curve"], "curve"))
        A, B = (v % p for v in pair(certificate["twist"], "twist"))
        require((4*a**3 + 27*b*b) % p != 0, "curve is singular")
        require((4*A**3 + 27*B*B) % p != 0, "twist is singular")
        require((A, B) == (a*d*d % p, b*d**3 % p), "supplied model does not match twist by d")
        L = witness_lcm(certificate["curve_witnesses"], p, a, b)
        M = witness_lcm(certificate["twist_witnesses"], p, A, B)
        return order_candidates(p, L, M)
    except (InvalidInput, KeyError) as error:
        return {"status": "invalid", "reason": str(error)}


def points(p, a, b):
    return [None] + [(x, y) for x in range(p) for y in range(p) if on_curve((x, y), p, a, b)]


def factor_small(n):
    result = []
    for q in range(2, n + 1):
        exponent = 0
        while n % q == 0:
            exponent += 1
            n //= q
        if exponent:
            result.append([q, exponent])
        if n == 1:
            break
    return result


def all_witnesses(pts, p, a):
    result = []
    for P in pts:
        acc = None
        for n in range(1, len(pts) + 1):
            acc = add(acc, P, p, a)
            if acc is None:
                result.append({"point": P, "order": n, "factors": factor_small(n)})
                break
        else:
            raise AssertionError("independent successive-addition order check failed")
    return result


def selftest():
    c = {"p": 29, "curve": [1, 8], "d": 2, "twist": [4, 6],
         "curve_witnesses": [{"point": [8, 8], "order": 8, "factors": [[2, 3]]}],
         "twist_witnesses": [{"point": [0, 8], "order": 9, "factors": [[3, 2]]}]}
    genuine = verify(c)
    independent_counts = [len(points(29, *model)) for model in (c["curve"], c["twist"])]
    check(independent_counts == [24, 36], "exhaustive point counts")
    check(genuine["status"] == "unique" and genuine["curve_order"] == 24 and
          genuine["twist_order"] == 36 and genuine["trace"] == 6, "genuine p=29 certificate")
    check(genuine == order_candidates(29, 8, 9), "curve and twist witness LCMs")
    ambiguous = order_candidates(29, 2, 2)
    check((ambiguous["first"], ambiguous["last"], ambiguous["count"]) == (20, 40, 11),
          "p=29 ambiguous regression")
    check(order_candidates(29, 7, 7)["reason"] == "incompatible_congruences", "incompatible CRT")
    check(order_candidates(29, 43, 1)["reason"] == "outside_hasse_interval", "empty interval")
    # Distinguish invalid evidence from a valid but weak or empty constraint list.
    trivial = {"point": None, "order": 1, "factors": []}
    weak = verify(dict(c, curve_witnesses=[], twist_witnesses=[trivial]))
    check(weak["status"] == "ambiguous" and weak["L"] == weak["M"] == 1, "trivial witnesses")
    overstated = {"point": [8, 8], "order": 16, "factors": [[2, 4]]}
    bad_cases = [
        dict(c, p=27), dict(c, p=3), dict(c, d=0), dict(c, d=1),
        dict(c, curve=[0, 0]), dict(c, twist=[0, 0]), dict(c, twist=[4, 7]),
        dict(c, curve_witnesses=[overstated]),
        dict(c, curve_witnesses=[dict(overstated, order=4, factors=[[2, 2]])]),
        dict(c, curve_witnesses=[dict(trivial, order=2, factors=[[2, 1]])]),
        dict(c, twist_witnesses=[dict(trivial, point=[0, 0])]),
        dict(c, curve_witnesses=[dict(c["curve_witnesses"][0], factors=[[2, 2]])]),
        dict(c, curve_witnesses=[dict(c["curve_witnesses"][0], factors=[[8, 1]])]),
        dict(c, curve_witnesses=[dict(c["curve_witnesses"][0], factors=[[2, 1], [2, 2]])]),
    ]
    for bad in bad_cases:
        check(verify(bad)["status"] == "invalid", "malformed certificate accepted")
    check("overstates" in verify(bad_cases[7])["reason"], "overstated order not caught by factor test")

    crt_trials = 0
    for p in (5, 7, 11, 13, 17, 19, 23, 29, 31):
        for L in range(1, 37):
            for M in range(1, 37):
                result = order_candidates(p, L, M)
                expected = [n for n in range(0, 2*(p+1)+1)
                            if (n-(p+1))**2 <= 4*p and n % L == 0 and (2*(p+1)-n) % M == 0]
                status = "none" if not expected else "unique" if len(expected) == 1 else "ambiguous"
                check(result["count"] == len(expected) and result["status"] == status, "CRT count")
                if expected:
                    check((result["first"], result["last"]) == (expected[0], expected[-1]), "CRT endpoints")
                crt_trials += 1

    demo, total_witnesses = [], 0
    for p, a, b, d in ((5, 1, 1, 2), (7, 1, 6, 3), (11, 1, 6, 2), (29, 1, 8, 2)):
        A, B = a*d*d % p, b*d**3 % p
        E, T = points(p, a, b), points(p, A, B)
        check(len(E) + len(T) == 2*(p+1), "exhaustive curve/twist order identity")
        data = {"p": p, "curve": [a,b], "d": d, "twist": [A,B],
                "curve_witnesses": all_witnesses(E, p, a), "twist_witnesses": all_witnesses(T, p, A)}
        outcome = verify(data)
        check(outcome["status"] in ("unique", "ambiguous"), "genuine input produced no candidates")
        check(len(E) in range(outcome["first"], outcome["last"]+1, outcome["period"]),
              "true order absent from certificate candidates")
        total_witnesses += len(E) + len(T)
        demo.append({"p": p, "curve": [a, b], "d": d, "orders": [len(E), len(T)],
                     "lcms": [outcome["L"], outcome["M"]], "status": outcome["status"]})
    print(json.dumps({"ok": True, "crt_trials": crt_trials, "invalid_regressions": len(bad_cases),
                      "full_models": len(demo), "genuine_witnesses": total_witnesses,
                      "p29_unique": genuine["curve_order"], "p29_ambiguous_count": ambiguous["count"],
                      "examples": demo}, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", help="JSON certificate; omit to run the regression suite")
    options = parser.parse_args()
    if options.input:
        with open(options.input, encoding="utf-8") as source:
            try:
                data = json.load(source)
            except json.JSONDecodeError as error:
                result = {"status": "invalid", "reason": str(error)}
            else:
                result = verify(data)
        print(json.dumps(result, sort_keys=True))
    else:
        selftest()

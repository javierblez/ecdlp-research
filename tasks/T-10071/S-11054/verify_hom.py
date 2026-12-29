#!/usr/bin/env python3
"""Independent finite-field verifier for T-10071 (fresh, from scratch).

Checks, for distinct primes p != r:
  * gcd(r, p) = 1,
  * the trace t = p + 1 - r satisfies t != 1,
  * the only additive group homomorphism Z/rZ -> Z/pZ is the zero map.

An additive hom Z/rZ -> Z/pZ is determined by y = phi(1) and is a hom
iff r*y = 0 in Z/pZ.  Since gcd(r,p)=1, r is invertible mod p, so the
only solution is y = 0; hence phi is identically zero.  For the control
case r = p (anomalous), the identity hom is nonzero, which is exactly
why the non-anomalous hypothesis r != p matters.

Prints a single JSON object on the last stdout line.
"""
import json
import math
from itertools import product


def is_prime(n: int) -> bool:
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


def additive_homs_count(p: int, r: int) -> int:
    """Number of additive homs Z/rZ -> Z/pZ, computed as #y in Z/pZ with r*y = 0."""
    return sum(1 for y in range(p) if (r * y) % p == 0)


def main() -> None:
    primes = [q for q in range(3, 30) if is_prime(q)]
    cases = []
    all_ok = True
    for p, r in product(primes, repeat=2):
        if p == r:
            continue
        gcd_one = math.gcd(r, p) == 1
        trace_ne_one = (p + 1 - r) != 1
        # only the zero hom when gcd(r,p)=1
        n_homs = additive_homs_count(p, r)
        zero_only = (n_homs == 1)
        ok = gcd_one and trace_ne_one and zero_only
        all_ok = all_ok and ok
        cases.append({
            "p": p, "r": r, "gcd_one": gcd_one,
            "trace_ne_one": trace_ne_one,
            "additive_homs": n_homs, "zero_only": zero_only, "ok": ok,
        })

    # Control: anomalous case r = p has nonzero homs (the identity).
    control = {"p": 11, "r": 11, "additive_homs": additive_homs_count(11, 11)}

    result = {
        "ok": all_ok,
        "cases_checked": len(cases),
        "all_distinct_prime_cases_ok": all_ok,
        "gcd_all_one": all(c["gcd_one"] for c in cases),
        "trace_all_ne_one": all(c["trace_ne_one"] for c in cases),
        "zero_homs_only": all(c["zero_only"] for c in cases),
        "anomalous_control_nonzero_homs": control["additive_homs"] > 1,
        "cases": cases,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
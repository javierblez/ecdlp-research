#!/usr/bin/env python3
"""
Pure-stdlib deterministic verifier for T-7659:
Cyclic group inversion orbit count and square roots of unity.

Checks:
1. General involution Burnside formula 2 * #orbits = |X| + |Fix(sigma)| (including identity).
2. Additive cyclic groups Z/nZ (inversion x -> -x mod n) for n = 1..40.
3. Multiplicative unit groups (Z/pZ)* (inversion x -> x^-1 mod p) for primes p in
   {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61}.
4. Non-cyclic finite abelian control groups (Z/2Z x Z/2Z, Z/2Z x Z/4Z, (Z/8Z)*, (Z/15Z)*)
   confirming the general commutative-group formula 2 * #orbits = |G| + #{x : x^2 = 1}
   while contrasting #{x : x^2 = 1} > gcd(|G|, 2) when G is not cyclic.

Pure finite-group algebra; no named-curve parameters and no security or attack claim.
"""

import json
import math
import time


def orbits_of_involution(elements, inv_fn):
    seen = set()
    orbits = []
    for x in elements:
        if x in seen:
            continue
        y = inv_fn(x)
        assert inv_fn(y) == x, f"Not an involution at {x}"
        orb = frozenset((x, y))
        orbits.append(orb)
        seen.update(orb)
    return orbits


def check_additive_cyclic(n_values):
    records = []
    violations = 0
    total_elements = 0
    for n in n_values:
        elems = list(range(n))
        inv_fn = lambda x, n=n: (-x) % n
        orbs = orbits_of_involution(elems, inv_fn)
        fixed = [x for x in elems if (x + x) % n == 0]
        g = math.gcd(n, 2)
        expected_orbits = (n + 1) // 2 if n % 2 == 1 else n // 2 + 1
        ok = (
            len(fixed) == g
            and 2 * len(orbs) == n + len(fixed)
            and 2 * len(orbs) == n + g
            and len(orbs) == expected_orbits
        )
        if not ok:
            violations += 1
        total_elements += n
        records.append({
            "n": n,
            "order": n,
            "sqrt_unity_count": len(fixed),
            "gcd_order_2": g,
            "orbit_count": len(orbs),
            "parity": "odd" if n % 2 == 1 else "even",
            "ok": ok,
        })
    return records, total_elements, violations


def check_prime_unit_groups(primes):
    records = []
    violations = 0
    total_elements = 0
    for p in primes:
        elems = list(range(1, p))
        order = p - 1
        inv_fn = lambda x, p=p: pow(x, p - 2, p)
        orbs = orbits_of_involution(elems, inv_fn)
        fixed = [x for x in elems if (x * x) % p == 1 % p]
        g = math.gcd(order, 2)
        expected_orbits = (order + 1) // 2 if order % 2 == 1 else order // 2 + 1
        ok = (
            len(fixed) == g
            and 2 * len(orbs) == order + len(fixed)
            and 2 * len(orbs) == order + g
            and len(orbs) == expected_orbits
        )
        if not ok:
            violations += 1
        total_elements += order
        records.append({
            "p": p,
            "order": order,
            "sqrt_unity_count": len(fixed),
            "gcd_order_2": g,
            "orbit_count": len(orbs),
            "is_identity_involution": (order <= 2),
            "ok": ok,
        })
    return records, total_elements, violations


def check_noncyclic_controls():
    controls = []
    violations = 0
    # Non-cyclic multiplicative unit groups (Z/mZ)*
    for m in (8, 12, 15, 24):
        elems = [x for x in range(1, m) if math.gcd(x, m) == 1]
        order = len(elems)
        inv_fn = lambda x, m=m: pow(x, -1, m)
        orbs = orbits_of_involution(elems, inv_fn)
        fixed = [x for x in elems if (x * x) % m == 1]
        burnside_ok = (2 * len(orbs) == order + len(fixed))
        strictly_more_roots = (len(fixed) > math.gcd(order, 2))
        if not (burnside_ok and strictly_more_roots):
            violations += 1
        controls.append({
            "group": f"(Z/{m}Z)*",
            "order": order,
            "sqrt_unity_count": len(fixed),
            "gcd_order_2": math.gcd(order, 2),
            "orbit_count": len(orbs),
            "burnside_ok": burnside_ok,
            "noncyclic_extra_roots": strictly_more_roots,
        })
    return controls, violations


def main():
    t0 = time.perf_counter()
    n_values = list(range(1, 41))
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

    add_records, add_elems, add_viol = check_additive_cyclic(n_values)
    unit_records, unit_elems, unit_viol = check_prime_unit_groups(primes)
    noncyclic_records, noncyclic_viol = check_noncyclic_controls()

    total_violations = add_viol + unit_viol + noncyclic_viol
    elapsed = round(time.perf_counter() - t0, 4)
    assert total_violations == 0

    payload = {
        "task": "T-7659",
        "ok": True,
        "violations": total_violations,
        "additive_cyclic_groups_checked": len(add_records),
        "additive_cyclic_elements_checked": add_elems,
        "prime_unit_groups_checked": len(unit_records),
        "prime_unit_elements_checked": unit_elems,
        "noncyclic_control_groups_checked": len(noncyclic_records),
        "identity_involution_cases_checked": sum(
            1 for r in add_records if r["order"] <= 2
        ) + sum(1 for r in unit_records if r["order"] <= 2),
        "odd_cyclic_cases": sum(1 for r in add_records if r["order"] % 2 == 1)
            + sum(1 for r in unit_records if r["order"] % 2 == 1),
        "even_cyclic_cases": sum(1 for r in add_records if r["order"] % 2 == 0)
            + sum(1 for r in unit_records if r["order"] % 2 == 0),
        "named_curve_parameters_used": False,
        "elapsed_s": elapsed,
        "scope_note": "Pure finite-group algebra verification; no named-curve parameters and no security or attack claim.",
        "noncyclic_controls": noncyclic_records,
    }
    print(f"T-7659 cyclic inversion verifier PASSED in {elapsed}s (0 violations)")
    print("ECDLP_RESULT_JSON:" + json.dumps(payload, separators=(",", ":")))


if __name__ == "__main__":
    main()

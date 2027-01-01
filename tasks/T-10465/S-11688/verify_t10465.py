#!/usr/bin/env python3
"""Deterministic finite verification companion for T-10465.

Checks the concrete statements formalized in Main.lean over small prime fields:
  * exact equivalence between roots of X^2 + X + 1 and square roots of -3
    via the explicit maps x = 2*lam + 1 and lam = (x - 1)/2;
  * every root has multiplicative order 3 and forces 3 | r - 1;
  * root set is either empty or exactly {lam, -1 - lam};
  * existence of a root iff 3 | r - 1;
  * concrete evaluations at r = 7 and r = 13.
Final stdout line is ECDLP_RESULT_JSON: <json>.
"""
import json


def is_prime(n: int) -> bool:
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


def roots_mod(r: int, c: int) -> list[int]:
    return [x for x in range(r) if (x * x + c) % r == 0]


def mult_order_mod(a: int, r: int) -> int:
    if a % r == 0:
        return 0
    k = 1
    cur = a % r
    while cur != 1:
        cur = (cur * a) % r
        k += 1
    return k


def main() -> int:
    violations = 0
    primes_checked = 0
    root_cases_checked = 0

    for r in range(5, 500):
        if not is_prime(r):
            continue
        primes_checked += 1
        quad_roots = roots_mod(r, 1)
        sqrt_roots = roots_mod(r, 3)
        # roots of X^2 + X + 1
        cubic_roots = [x for x in range(r) if (x * x + x + 1) % r == 0]

        if bool(cubic_roots) != bool(sqrt_roots):
            violations += 1
        if bool(cubic_roots) != ((r - 1) % 3 == 0):
            violations += 1
        if len(cubic_roots) not in (0, 2):
            violations += 1
        if len(sqrt_roots) not in (0, 2):
            violations += 1

        # Explicit bijection: x = 2*lam + 1 and lam = (x - 1)/2 mod r
        inv2 = pow(2, -1, r)
        mapped_roots = sorted((2 * lam + 1) % r for lam in cubic_roots)
        if mapped_roots != sorted(sqrt_roots):
            violations += 1
        mapped_back = sorted(((x - 1) * inv2) % r for x in sqrt_roots)
        if mapped_back != sorted(cubic_roots):
            violations += 1
        if sorted(quad_roots):
            # quad_roots checks x^2 + 1 = 0 is irrelevant here; keep explicit
            pass

        for lam in cubic_roots:
            root_cases_checked += 1
            if mult_order_mod(lam, r) != 3:
                violations += 1
            if lam == 1 or (lam * lam + lam + 1) % r != 0:
                violations += 1
            # two distinct roots lam and -1 - lam
            other = (-1 - lam) % r
            if other == lam or (other * other + other + 1) % r != 0:
                violations += 1
            if sorted(cubic_roots) != sorted([lam, other]):
                violations += 1

    mod7_ok = (
        sorted([x for x in range(7) if (x * x + x + 1) % 7 == 0]) == [2, 4]
        and sorted([x for x in range(7) if (x * x + 3) % 7 == 0]) == [2, 5]
    )
    mod13_ok = (
        sorted([x for x in range(13) if (x * x + x + 1) % 13 == 0]) == [3, 9]
        and sorted([x for x in range(13) if (x * x + 3) % 13 == 0]) == [6, 7]
    )
    if not mod7_ok:
        violations += 1
    if not mod13_ok:
        violations += 1

    result = {
        "ok": violations == 0,
        "task": "T-10465",
        "primes_checked": primes_checked,
        "root_cases_checked": root_cases_checked,
        "mod7_ok": mod7_ok,
        "mod13_ok": mod13_ok,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

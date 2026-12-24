#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for cube bijection/reindexing when p = 2 mod 3."""
import json


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    primes = [p for p in range(5, 48) if is_prime(p) and p % 3 == 2]
    violations = 0
    bijection_checks = 0
    unique_root_checks = 0
    sum_cube_checks = 0
    sum_cube_add_checks = 0
    for p in primes:
        cubes = [pow(x, 3, p) for x in range(p)]
        bijection_checks += 1
        if len(set(cubes)) != p or set(cubes) != set(range(p)):
            violations += 1
        for a in range(p):
            roots = [x for x in range(p) if pow(x, 3, p) == a]
            unique_root_checks += 1
            if len(roots) != 1:
                violations += 1
        f = lambda z: pow(z, 2, p)
        sum_cube_checks += 1
        if sum(f(z) for z in cubes) % p != sum(f(y) for y in range(p)) % p:
            violations += 1
        for b in range(p):
            sum_cube_add_checks += 1
            if sum(pow((pow(x, 3, p) + b) % p, 2, p) for x in range(p)) % p != sum(pow(y, 2, p) for y in range(p)) % p:
                violations += 1
    out = {
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "bijection_checks": bijection_checks,
        "unique_cube_root_checks": unique_root_checks,
        "sum_comp_cube_checks": sum_cube_checks,
        "sum_comp_cube_add_checks": sum_cube_add_checks,
        "named_curve_parameters_used": False,
    }
    print("Cube bijection/reindexing verifier: synthetic prime fields p=2 mod 3 only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

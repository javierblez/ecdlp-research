#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8751.

Verifies the symmetric cubic product identity and its rearranged form:
    (x + y)*(y + z)*(z + x) + x*y*z = (x + y + z)*(x*y + y*z + z*x)
    (x + y)*(y + z)*(z + x)         = (x + y + z)*(x*y + y*z + z*x) - x*y*z
and the companion identity (x+y+z)^3 - (x^3+y^3+z^3) = 3*(x+y)*(y+z)*(z+x)
exhaustively across all 31^3 = 29,791 integer triples (x, y, z) in [-15, 15]^3
and across modular instances for primes p in {101, 1009, 10007} (1,000
deterministic random triples per prime = 3,000 modular triples).

Emits flat, deterministic, timing-free scalar ECDLP_RESULT_JSON.
Pure algebraic identity verification; no named curves or complexity/security claims.
"""
import json
import random
import sys
import time


def is_prime(n):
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


def main():
    t0 = time.perf_counter()
    violations = 0

    # Part 1: Exhaustive integer triples in [-15, 15]^3
    int_checked = 0
    int_primary_ok = 0
    int_rearranged_ok = 0
    int_cube_sum_ok = 0

    for x in range(-15, 16):
        for y in range(-15, 16):
            xy = x + y
            for z in range(-15, 16):
                int_checked += 1
                prod = xy * (y + z) * (z + x)
                xyz = x * y * z
                e1 = x + y + z
                e2 = x * y + y * z + z * x
                if prod + xyz == e1 * e2:
                    int_primary_ok += 1
                else:
                    violations += 1
                if prod == e1 * e2 - xyz:
                    int_rearranged_ok += 1
                else:
                    violations += 1
                if e1**3 - (x**3 + y**3 + z**3) == 3 * prod:
                    int_cube_sum_ok += 1
                else:
                    violations += 1

    # Part 2: Modular instances for primes 101, 1009, 10007 (1,000 each)
    rng = random.Random(8751)
    primes = (101, 1009, 10007)
    per_prime = 1000
    mod_primary_total = 0
    mod_rearranged_total = 0
    out = {
        "task": "T-8751",
        "int_min": -15,
        "int_max": 15,
        "int_triples_checked": int_checked,
        "int_primary_matched": int_primary_ok,
        "int_rearranged_matched": int_rearranged_ok,
        "int_cube_sum_matched": int_cube_sum_ok,
        "mod_primes_count": len(primes),
        "mod_per_prime": per_prime,
        "seed": 8751,
    }

    for p in primes:
        if not is_prime(p):
            violations += 1
        p_ok = 0
        r_ok = 0
        for _ in range(per_prime):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            prod = ((x + y) * (y + z) % p) * (z + x) % p
            xyz = (x * y % p) * z % p
            e1 = (x + y + z) % p
            e2 = (x * y + y * z + z * x) % p
            e1e2 = (e1 * e2) % p
            if (prod + xyz) % p == e1e2:
                p_ok += 1
                mod_primary_total += 1
            else:
                violations += 1
            if prod == (e1e2 - xyz) % p:
                r_ok += 1
                mod_rearranged_total += 1
            else:
                violations += 1
        out[f"mod_{p}_primary_matched"] = p_ok
        out[f"mod_{p}_rearranged_matched"] = r_ok

    ok = (
        violations == 0
        and int_checked == 29791
        and int_primary_ok == 29791
        and int_rearranged_ok == 29791
        and int_cube_sum_ok == 29791
        and mod_primary_total == 3000
        and mod_rearranged_total == 3000
    )
    out.update({
        "mod_primary_total_matched": mod_primary_total,
        "mod_rearranged_total_matched": mod_rearranged_total,
        "violations": violations,
        "ok": ok,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8751 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for cubic sum/difference factorizations:

  a^3 + b^3 = (a+b)(a^2 - ab + b^2)
  a^3 - b^3 = (a-b)(a^2 + ab + b^2)
  a^3 + b^3 + c^3 - 3abc = (a+b+c)(a^2+b^2+c^2 - ab - ac - bc)
  over fields: a + b + c = 0 -> a^3 + b^3 + c^3 = 3abc

Exact integer checks use deterministic small ranges; modular checks use
deterministic grids plus seeded triples for primes 101, 1009, 10007.
Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental finite check
only; the Lean artifact proves the general identities.
"""
import json
import random


def main():
    violations = 0
    add_total = 0
    add_ok = 0
    for a in range(-30, 31):
        for b in range(-30, 31):
            add_total += 1
            if a ** 3 + b ** 3 == (a + b) * (a * a - a * b + b * b):
                add_ok += 1
            else:
                violations += 1

    sub_total = 0
    sub_ok = 0
    for a in range(-30, 31):
        for b in range(-30, 31):
            sub_total += 1
            if a ** 3 - b ** 3 == (a - b) * (a * a + a * b + b * b):
                sub_ok += 1
            else:
                violations += 1

    tri_total = 0
    tri_ok = 0
    for a in range(-10, 11):
        for b in range(-10, 11):
            for c in range(-10, 11):
                tri_total += 1
                lhs = a ** 3 + b ** 3 + c ** 3 - 3 * a * b * c
                rhs = (a + b + c) * (
                    a * a + b * b + c * c - a * b - a * c - b * c
                )
                if lhs == rhs:
                    tri_ok += 1
                else:
                    violations += 1

    zero_total = 0
    zero_ok = 0
    for a in range(-15, 16):
        for b in range(-15, 16):
            c = -a - b
            zero_total += 1
            if a + b + c == 0 and a ** 3 + b ** 3 + c ** 3 == 3 * a * b * c:
                zero_ok += 1
            else:
                violations += 1

    mod_pair_total = 0
    mod_add_ok = 0
    mod_sub_ok = 0
    mod_tri_total = 0
    mod_tri_ok = 0
    mod_zero_total = 0
    mod_zero_ok = 0
    for p, grid in ((101, 15), (1009, 9), (10007, 7)):
        rng = random.Random(851700 + p)
        for a in range(grid):
            for b in range(grid):
                mod_pair_total += 1
                if (a ** 3 + b ** 3) % p == (a + b) * (a * a - a * b + b * b) % p:
                    mod_add_ok += 1
                else:
                    violations += 1
                if (a ** 3 - b ** 3) % p == (a - b) * (a * a + a * b + b * b) % p:
                    mod_sub_ok += 1
                else:
                    violations += 1
        for a in range(grid):
            for b in range(grid):
                for c in range(grid):
                    mod_tri_total += 1
                    lhs = (a ** 3 + b ** 3 + c ** 3 - 3 * a * b * c) % p
                    rhs = (a + b + c) * (
                        a * a + b * b + c * c - a * b - a * c - b * c
                    ) % p
                    if lhs == rhs:
                        mod_tri_ok += 1
                    else:
                        violations += 1
        for _ in range(300):
            a = rng.randrange(p)
            b = rng.randrange(p)
            c = (-a - b) % p
            mod_zero_total += 1
            if (a + b + c) % p == 0 and (
                a ** 3 + b ** 3 + c ** 3 - 3 * a * b * c
            ) % p == 0:
                mod_zero_ok += 1
            else:
                violations += 1

    out = {
        "task": "proposal_cubic_sum_factor",
        "add_cases_total": add_total,
        "add_cases_ok": add_ok,
        "sub_cases_total": sub_total,
        "sub_cases_ok": sub_ok,
        "triple_cases_total": tri_total,
        "triple_cases_ok": tri_ok,
        "integer_zero_sum_total": zero_total,
        "integer_zero_sum_ok": zero_ok,
        "modular_pair_cases_total": mod_pair_total,
        "modular_add_ok": mod_add_ok,
        "modular_sub_ok": mod_sub_ok,
        "modular_triple_cases_total": mod_tri_total,
        "modular_triple_ok": mod_tri_ok,
        "modular_zero_sum_cases_total": mod_zero_total,
        "modular_zero_sum_ok": mod_zero_ok,
        "no_named_curve_or_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and add_ok == add_total
            and sub_ok == sub_total
            and tri_ok == tri_total
            and zero_ok == zero_total
            and mod_add_ok == mod_pair_total
            and mod_sub_ok == mod_pair_total
            and mod_tri_ok == mod_tri_total
            and mod_zero_ok == mod_zero_total
        ),
    }
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print("Cubic sum factorization verifier.")
    print(
        f"add={add_ok}/{add_total}, sub={sub_ok}/{sub_total}, "
        f"triple={tri_ok}/{tri_total}, zero_sum={zero_ok}/{zero_total}, "
        f"violations={violations}"
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()

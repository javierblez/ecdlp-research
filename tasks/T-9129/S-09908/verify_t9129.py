#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9129:
Ternary norm product identity:
  (x^2+y^2+z^2+x*y+y*z+z*x)*(x^2+y^2+z^2-x*y-y*z-z*x)
    = x^4+y^4+z^4+x^2*y^2+y^2*z^2+z^2*x^2-2*x*y*z*(x+y+z)

Checks:
  - All 25^3 = 15,625 exact integer triples (x, y, z) in [-12, 12]^3
    (main identity + elementary symmetric form + 4x sum-of-squares form);
  - 1,000 deterministic random modular triples each for primes 101, 1009, 10007
    (3,000 modular checks total).

Emits flat timing-free scalar ECDLP_RESULT_JSON on the last stdout line.
No named curves and no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 9129
INT_LO = -12
INT_HI = 12
MOD_PRIMES = (101, 1009, 10007)
MOD_SAMPLES_PER_PRIME = 1000


def is_prime_trial(n: int) -> bool:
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


def main() -> int:
    t0 = time.perf_counter()
    violations = 0

    int_total = 0
    int_ok = 0
    int_symm_ok = 0
    int_sos_ok = 0
    for x in range(INT_LO, INT_HI + 1):
        x2 = x * x
        x4 = x2 * x2
        for y in range(INT_LO, INT_HI + 1):
            y2 = y * y
            y4 = y2 * y2
            xy = x * y
            for z in range(INT_LO, INT_HI + 1):
                int_total += 1
                z2 = z * z
                z4 = z2 * z2
                a_sum = x2 + y2 + z2
                b_sum = xy + y * z + z * x
                lhs = (a_sum + b_sum) * (a_sum - b_sum)
                rhs = x4 + y4 + z4 + x2 * y2 + y2 * z2 + z2 * x2 - 2 * xy * z * (x + y + z)
                if lhs == rhs:
                    int_ok += 1
                else:
                    violations += 1
                e1 = x + y + z
                e2 = b_sum
                if rhs == e1 ** 4 - 4 * e1 * e1 * e2 + 3 * e2 * e2:
                    int_symm_ok += 1
                else:
                    violations += 1
                sos = (
                    ((x + y) ** 2 + (y + z) ** 2 + (z + x) ** 2)
                    * ((x - y) ** 2 + (y - z) ** 2 + (z - x) ** 2)
                )
                if 4 * rhs == sos and rhs >= 0:
                    int_sos_ok += 1
                else:
                    violations += 1

    rng = random.Random(SEED)
    mod_total = 0
    mod_ok = 0
    out = {
        "task": "T-9129",
        "seed": SEED,
        "int_range_min": INT_LO,
        "int_range_max": INT_HI,
        "int_triples_total": int_total,
        "int_triples_ok": int_ok,
        "int_symm_ok": int_symm_ok,
        "int_sos_nonneg_ok": int_sos_ok,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "no_ecdlp_security_claim": True,
    }

    for p in MOD_PRIMES:
        if not is_prime_trial(p):
            violations += 1
        p_ok = 0
        for _ in range(MOD_SAMPLES_PER_PRIME):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            mod_total += 1
            x2 = (x * x) % p
            y2 = (y * y) % p
            z2 = (z * z) % p
            a_sum = (x2 + y2 + z2) % p
            b_sum = (x * y + y * z + z * x) % p
            lhs = ((a_sum + b_sum) * (a_sum - b_sum)) % p
            rhs = (
                x2 * x2 + y2 * y2 + z2 * z2
                + x2 * y2 + y2 * z2 + z2 * x2
                - 2 * x * y * z * (x + y + z)
            ) % p
            if lhs == rhs:
                p_ok += 1
                mod_ok += 1
            else:
                violations += 1
        out[f"mod_{p}_ok"] = p_ok

    ok_all = (
        violations == 0
        and int_ok == int_total == 15625
        and int_symm_ok == int_total
        and int_sos_ok == int_total
        and mod_ok == mod_total == 3000
    )
    out.update({
        "mod_triples_total": mod_total,
        "mod_triples_ok": mod_ok,
        "violations": violations,
        "ok": ok_all,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9129 in {elapsed:.4f}s: int={int_ok}/{int_total}, "
        f"mod={mod_ok}/{mod_total}, violations={violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON: {compact}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())

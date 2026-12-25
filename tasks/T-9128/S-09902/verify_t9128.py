#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9128:
Four-square symmetry identity:
  (x+y+z)^2 + (x+y-z)^2 + (x-y+z)^2 + (-x+y+z)^2 = 4*(x^2+y^2+z^2)

Checks:
  - All 25^3 = 15,625 exact integer triples (x, y, z) in [-12, 12]^3;
  - 1,000 deterministic random modular triples each for primes 101, 1009, 10007
    (3,000 modular checks total), plus cross-polarization & Hadamard-4 spot checks.

Emits flat timing-free scalar ECDLP_RESULT_JSON on the last stdout line.
No named curves and no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 9128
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
    int_polar_ok = 0
    for x in range(INT_LO, INT_HI + 1):
        for y in range(INT_LO, INT_HI + 1):
            for z in range(INT_LO, INT_HI + 1):
                int_total += 1
                s1 = x + y + z
                s2 = x + y - z
                s3 = x - y + z
                s4 = -x + y + z
                lhs = s1 * s1 + s2 * s2 + s3 * s3 + s4 * s4
                rhs = 4 * (x * x + y * y + z * z)
                if lhs == rhs:
                    int_ok += 1
                else:
                    violations += 1
                if s1 * s1 + s2 * s2 - s3 * s3 - s4 * s4 == 8 * x * y:
                    int_polar_ok += 1
                else:
                    violations += 1

    rng = random.Random(SEED)
    mod_total = 0
    mod_ok = 0
    out = {
        "task": "T-9128",
        "seed": SEED,
        "int_range_min": INT_LO,
        "int_range_max": INT_HI,
        "int_triples_total": int_total,
        "int_triples_ok": int_ok,
        "int_polar_ok": int_polar_ok,
        "mod_samples_per_prime": MOD_SAMPLES_PER_PRIME,
        "no_ecdlp_security_claim": True,
    }

    for p in MOD_PRIMES:
        if not is_prime_trial(p):
            violations += 1
        p_ok = 0
        h4_ok = 0
        for _ in range(MOD_SAMPLES_PER_PRIME):
            x = rng.randrange(p)
            y = rng.randrange(p)
            z = rng.randrange(p)
            w = rng.randrange(p)
            mod_total += 1
            lhs = (
                pow(x + y + z, 2, p)
                + pow(x + y - z, 2, p)
                + pow(x - y + z, 2, p)
                + pow(-x + y + z, 2, p)
            ) % p
            rhs = (4 * (x * x + y * y + z * z)) % p
            if lhs == rhs:
                p_ok += 1
                mod_ok += 1
            else:
                violations += 1
            lhs4 = (
                pow(x + y + z + w, 2, p)
                + pow(x + y - z - w, 2, p)
                + pow(x - y + z - w, 2, p)
                + pow(x - y - z + w, 2, p)
            ) % p
            rhs4 = (4 * (x * x + y * y + z * z + w * w)) % p
            if lhs4 == rhs4:
                h4_ok += 1
            else:
                violations += 1
        out[f"mod_{p}_ok"] = p_ok
        out[f"mod_{p}_h4_ok"] = h4_ok

    ok_all = (
        violations == 0
        and int_ok == int_total == 15625
        and int_polar_ok == int_total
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
        f"Completed T-9128 in {elapsed:.4f}s: int={int_ok}/{int_total}, "
        f"mod={mod_ok}/{mod_total}, violations={violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON: {compact}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())

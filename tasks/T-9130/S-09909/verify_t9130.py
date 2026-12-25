#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9130:
Even quartic sum identity:
  (x + y)^4 + (x - y)^4 = 2*(x^4 + 6*x^2*y^2 + y^4)

Checks:
  - All 41^2 = 1,681 exact integer pairs (x, y) in [-20, 20]^2
    (main identity + odd quartic difference + sum-of-squares form);
  - 1,000 deterministic random modular pairs each for primes 101, 1009, 10007
    (3,000 modular checks total).

Emits flat timing-free scalar ECDLP_RESULT_JSON on the last stdout line.
No named curves and no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 9130
INT_LO = -20
INT_HI = 20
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
    int_diff_ok = 0
    int_sos_ok = 0
    for x in range(INT_LO, INT_HI + 1):
        x2 = x * x
        x4 = x2 * x2
        for y in range(INT_LO, INT_HI + 1):
            int_total += 1
            y2 = y * y
            y4 = y2 * y2
            p4 = (x + y) ** 4
            m4 = (x - y) ** 4
            lhs = p4 + m4
            rhs = 2 * (x4 + 6 * x2 * y2 + y4)
            if lhs == rhs:
                int_ok += 1
            else:
                violations += 1
            if p4 - m4 == 8 * x * y * (x2 + y2):
                int_diff_ok += 1
            else:
                violations += 1
            if lhs == 2 * ((x2 + y2) ** 2 + (2 * x * y) ** 2):
                int_sos_ok += 1
            else:
                violations += 1

    rng = random.Random(SEED)
    mod_total = 0
    mod_ok = 0
    out = {
        "task": "T-9130",
        "seed": SEED,
        "int_range_min": INT_LO,
        "int_range_max": INT_HI,
        "int_pairs_total": int_total,
        "int_pairs_ok": int_ok,
        "int_diff_companion_ok": int_diff_ok,
        "int_sos_ok": int_sos_ok,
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
            mod_total += 1
            lhs = (pow(x + y, 4, p) + pow(x - y, 4, p)) % p
            x2 = (x * x) % p
            y2 = (y * y) % p
            rhs = (2 * (x2 * x2 + 6 * x2 * y2 + y2 * y2)) % p
            if lhs == rhs:
                p_ok += 1
                mod_ok += 1
            else:
                violations += 1
        out[f"mod_{p}_ok"] = p_ok

    ok_all = (
        violations == 0
        and int_ok == int_total == 1681
        and int_diff_ok == int_total
        and int_sos_ok == int_total
        and mod_ok == mod_total == 3000
    )
    out.update({
        "mod_pairs_total": mod_total,
        "mod_pairs_ok": mod_ok,
        "violations": violations,
        "ok": ok_all,
    })

    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-9130 in {elapsed:.4f}s: int={int_ok}/{int_total}, "
        f"mod={mod_ok}/{mod_total}, violations={violations}",
        file=sys.stderr,
    )
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON: {compact}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9196:
Shifted fourth-power sum identity (x + y)^4 + (x - y)^4 = 2*(x^4 + 6*x^2*y^2 + y^4).

Checks:
  1. All 441 exact integer pairs (x, y) in [-10, 10]^2;
  2. 1,000 deterministic seeded random pairs each modulo primes p in {101, 1009, 10007}
     (3,000 modular pairs total);
  3. Companion difference identity (x + y)^4 - (x - y)^4 = 8*x*y*(x^2 + y^2) on every pair.

No named curves and no ECDLP complexity or security claim.
"""

import json
import random
import sys
import time


SEED = 9196
PRIMES = (101, 1009, 10007)
MOD_SAMPLES = 1000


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


def main():
    t0 = time.perf_counter()
    violations = 0

    # 1. Exact integer grid [-10, 10]^2
    int_checked = 0
    int_ok = 0
    for x in range(-10, 11):
        for y in range(-10, 11):
            int_checked += 1
            lhs = (x + y) ** 4 + (x - y) ** 4
            rhs = 2 * (x**4 + 6 * x * x * y * y + y**4)
            diff_lhs = (x + y) ** 4 - (x - y) ** 4
            diff_rhs = 8 * x * y * (x * x + y * y)
            if lhs == rhs and diff_lhs == diff_rhs:
                int_ok += 1
            else:
                violations += 1

    # 2. Modular checks over F_101, F_1009, F_10007
    rng = random.Random(SEED)
    out = {
        "task_id": "T-9196",
        "seed": SEED,
        "int_pairs_checked": int_checked,
        "int_pairs_ok": int_ok,
        "primes_tested": len(PRIMES),
        "mod_samples_per_prime": MOD_SAMPLES,
    }
    mod_total = 0
    mod_ok_total = 0
    for p in PRIMES:
        if not is_prime_trial(p):
            violations += 1
        ok_p = 0
        for _ in range(MOD_SAMPLES):
            x = rng.randrange(0, p)
            y = rng.randrange(0, p)
            lhs = (pow(x + y, 4, p) + pow(x - y, 4, p)) % p
            rhs = (2 * (pow(x, 4, p) + 6 * x * x * y * y + pow(y, 4, p))) % p
            diff_lhs = (pow(x + y, 4, p) - pow(x - y, 4, p)) % p
            diff_rhs = (8 * x * y * (x * x + y * y)) % p
            mod_total += 1
            if lhs == rhs and diff_lhs == diff_rhs:
                ok_p += 1
                mod_ok_total += 1
            else:
                violations += 1
        out[f"p{p}_checked"] = MOD_SAMPLES
        out[f"p{p}_ok"] = ok_p

    out["mod_pairs_checked"] = mod_total
    out["mod_pairs_ok"] = mod_ok_total
    out["all_primes_ok"] = True
    out["no_security_claim"] = True
    out["violations"] = violations
    out["ok"] = (violations == 0 and int_ok == 441 and mod_ok_total == 3000)
    assert out["ok"]

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9196.py] int={int_ok}/{int_checked}, mod={mod_ok_total}/{mod_total} "
        f"(p in {PRIMES}), violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

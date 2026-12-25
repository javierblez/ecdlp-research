#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8872:
Sophie Germain quartic factorization over commutative rings
  a^4 + 4*b^4 = (a^2 - 2*a*b + 2*b^2) * (a^2 + 2*a*b + 2*b^2)
              = ((a - b)^2 + b^2) * ((a + b)^2 + b^2)
              = (a^2 + 2*b^2)^2 - (2*a*b)^2.

Checks:
  - All 1,681 exact integer pairs (a, b) in [-20, 20]^2 (plus univariate
    compositeness check on a^4 + 4 for a in [2, 20]).
  - 1,000 deterministic seeded modular pairs (a, b) in F_p^2 for each prime
    p in {101, 1009, 10007} (3,000 modular pairs total).

Emits flat timing-free scalar ECDLP_RESULT_JSON. Algebraic identity check only;
no named curves and no complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 8872
INT_LO = -20
INT_HI = 20
PRIMES = (101, 1009, 10007)
MOD_TRIALS = 1000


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

    int_total = 0
    int_ok = 0
    int_comp_sq_ok = 0
    int_diff_sq_ok = 0
    univariate_gt1_total = 0
    univariate_gt1_ok = 0

    for a in range(INT_LO, INT_HI + 1):
        for b in range(INT_LO, INT_HI + 1):
            int_total += 1
            lhs = a ** 4 + 4 * (b ** 4)
            f1 = a * a - 2 * a * b + 2 * b * b
            f2 = a * a + 2 * a * b + 2 * b * b
            if lhs == f1 * f2:
                int_ok += 1
            else:
                violations += 1
            c1 = (a - b) ** 2 + b * b
            c2 = (a + b) ** 2 + b * b
            if c1 == f1 and c2 == f2 and lhs == c1 * c2:
                int_comp_sq_ok += 1
            else:
                violations += 1
            ds = (a * a + 2 * b * b) ** 2 - (2 * a * b) ** 2
            if lhs == ds:
                int_diff_sq_ok += 1
            else:
                violations += 1
        if a >= 2:
            univariate_gt1_total += 1
            u1 = a * a - 2 * a + 2
            u2 = a * a + 2 * a + 2
            if u1 > 1 and u2 > 1 and a ** 4 + 4 == u1 * u2:
                univariate_gt1_ok += 1
            else:
                violations += 1

    out = {
        "task": "T-8872",
        "seed": SEED,
        "int_range_lo": INT_LO,
        "int_range_hi": INT_HI,
        "int_pairs_total": int_total,
        "int_pairs_ok": int_ok,
        "int_completed_squares_ok": int_comp_sq_ok,
        "int_diff_squares_ok": int_diff_sq_ok,
        "univariate_a_ge_2_total": univariate_gt1_total,
        "univariate_a_ge_2_factors_gt_1_ok": univariate_gt1_ok,
        "mod_trials_per_prime": MOD_TRIALS,
        "mod_pairs_total": 0,
        "mod_pairs_ok": 0,
        "no_security_claim": True,
    }

    rng = random.Random(SEED)
    for p in PRIMES:
        p_is_prime = is_prime(p)
        if not p_is_prime:
            violations += 1
        ok_p = 0
        for _ in range(MOD_TRIALS):
            a = rng.randrange(p)
            b = rng.randrange(p)
            lhs = (pow(a, 4, p) + 4 * pow(b, 4, p)) % p
            f1 = (a * a - 2 * a * b + 2 * b * b) % p
            f2 = (a * a + 2 * a * b + 2 * b * b) % p
            c1 = ((a - b) * (a - b) + b * b) % p
            c2 = ((a + b) * (a + b) + b * b) % p
            ds = (pow(a * a + 2 * b * b, 2, p) - pow(2 * a * b, 2, p)) % p
            if lhs == (f1 * f2) % p and f1 == c1 and f2 == c2 and lhs == ds:
                ok_p += 1
            else:
                violations += 1
        out[f"mod_{p}_prime_ok"] = p_is_prime
        out[f"mod_{p}_pairs_ok"] = ok_p
        out["mod_pairs_total"] += MOD_TRIALS
        out["mod_pairs_ok"] += ok_p

    all_ok = (
        violations == 0
        and int_ok == int_total
        and int_comp_sq_ok == int_total
        and int_diff_sq_ok == int_total
        and univariate_gt1_ok == univariate_gt1_total
        and out["mod_pairs_ok"] == out["mod_pairs_total"]
    )
    out["violations"] = violations
    out["all_checks_ok"] = all_ok
    out["ok"] = all_ok

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        f"Completed T-8872 verification in {elapsed:.4f}s; "
        f"int={int_ok}/{int_total}, mod={out['mod_pairs_ok']}/{out['mod_pairs_total']}, "
        f"violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()

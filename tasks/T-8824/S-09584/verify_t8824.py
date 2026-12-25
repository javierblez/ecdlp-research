#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8824:
Four-variable Walsh square identity
    (a+b+c+d)^2 + (a+b-c-d)^2 + (a-b+c-d)^2 + (a-b-c+d)^2 = 4*(a^2+b^2+c^2+d^2)
over exact integer quadruples a, b, c, d in [-8, 8] (all 17^4 = 83,521
quadruples) and modular rings Z/pZ for p in {101, 1009, 10007} (1,000
random quadruples each).

Emits flat, deterministic, timing-free scalar ECDLP_RESULT_JSON.
Pure algebraic ring identity verification; no named curves and no ECDLP
complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 8824
INT_LO = -8
INT_HI = 8
MOD_PRIMES = (101, 1009, 10007)
MOD_TRIALS_PER_PRIME = 1000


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


def walsh4(a, b, c, d):
    return (
        a + b + c + d,
        a + b - c - d,
        a - b + c - d,
        a - b - c + d,
    )


def main():
    t0 = time.perf_counter()
    violations = 0

    int_checked = 0
    int_ok = 0
    int_involution_ok = 0
    for a in range(INT_LO, INT_HI + 1):
        for b in range(INT_LO, INT_HI + 1):
            for c in range(INT_LO, INT_HI + 1):
                for d in range(INT_LO, INT_HI + 1):
                    int_checked += 1
                    w0, w1, w2, w3 = walsh4(a, b, c, d)
                    lhs = w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3
                    rhs = 4 * (a * a + b * b + c * c + d * d)
                    if lhs == rhs:
                        int_ok += 1
                    else:
                        violations += 1
                    u0, u1, u2, u3 = walsh4(w0, w1, w2, w3)
                    if u0 == 4 * a and u1 == 4 * b and u2 == 4 * c and u3 == 4 * d:
                        int_involution_ok += 1
                    else:
                        violations += 1

    rng = random.Random(SEED)
    mod_checked_total = 0
    mod_ok_total = 0
    bilinear_ok_total = 0

    out = {
        "task": "T-8824",
        "seed": SEED,
        "int_range_min": INT_LO,
        "int_range_max": INT_HI,
        "int_quadruples_checked": int_checked,
        "int_quadruples_ok": int_ok,
        "int_involution_ok": int_involution_ok,
        "mod_trials_per_prime": MOD_TRIALS_PER_PRIME,
        "no_named_curves": True,
        "no_security_claim": True,
    }

    for p in MOD_PRIMES:
        p_is_prime = is_prime(p)
        if not p_is_prime:
            violations += 1
        p_ok = 0
        for _ in range(MOD_TRIALS_PER_PRIME):
            a = rng.randrange(p)
            b = rng.randrange(p)
            c = rng.randrange(p)
            d = rng.randrange(p)
            w0, w1, w2, w3 = walsh4(a, b, c, d)
            lhs = (w0 * w0 + w1 * w1 + w2 * w2 + w3 * w3) % p
            rhs = (4 * (a * a + b * b + c * c + d * d)) % p
            mod_checked_total += 1
            if lhs == rhs:
                p_ok += 1
                mod_ok_total += 1
            else:
                violations += 1

            # Also check bilinear Parseval against a second random quadruple
            a2 = rng.randrange(p)
            b2 = rng.randrange(p)
            c2 = rng.randrange(p)
            d2 = rng.randrange(p)
            v0, v1, v2, v3 = walsh4(a2, b2, c2, d2)
            blhs = (w0 * v0 + w1 * v1 + w2 * v2 + w3 * v3) % p
            brhs = (4 * (a * a2 + b * b2 + c * c2 + d * d2)) % p
            if blhs == brhs:
                bilinear_ok_total += 1
            else:
                violations += 1

        out[f"mod_{p}_prime_ok"] = p_is_prime
        out[f"mod_{p}_quadruples_ok"] = p_ok

    out.update({
        "mod_quadruples_checked": mod_checked_total,
        "mod_quadruples_ok": mod_ok_total,
        "mod_bilinear_parseval_ok": bilinear_ok_total,
        "violations": violations,
        "ok": (
            violations == 0
            and int_ok == int_checked
            and int_involution_ok == int_checked
            and mod_ok_total == mod_checked_total
            and bilinear_ok_total == mod_checked_total
        ),
    })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8824 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

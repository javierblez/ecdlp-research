#!/usr/bin/env python3
"""T-9029 verifier: signed cube sum identity (x+y)^3 + (x-y)^3 = 2*x*(x^2 + 3*y^2).

Pure Python standard library, deterministic (fixed seed), timing-free.
Checks:
  1. Exact integer sweep over all pairs (x, y) in [-25, 25] x [-25, 25].
  2. Modular instances over prime fields F_p for p in {101, 1009, 10007},
     1000 seeded pseudo-random pairs (x, y) each.

Emits one flat, scalar-valued ECDLP_RESULT_JSON line. No named curves and
no ECDLP complexity or security claim; this verifies a pure algebraic
polynomial identity.
"""
import json
import random

SEED = 9029
BOX_LIMIT = 25
PRIMES = [101, 1009, 10007]
PAIRS_PER_PRIME = 1000


def identity_holds(x, y, p=None):
    """Check (x+y)^3 + (x-y)^3 == 2*x*(x^2 + 3*y^2), optionally mod p."""
    if p is None:
        lhs = (x + y) ** 3 + (x - y) ** 3
        rhs = 2 * x * (x * x + 3 * y * y)
        return lhs == rhs
    lhs = (pow(x + y, 3, p) + pow(x - y, 3, p)) % p
    rhs = (2 * x * (x * x + 3 * y * y)) % p
    return lhs == rhs


def main():
    rng = random.Random(SEED)
    violations = 0
    total = 0

    # 1. Exact integer sweep over the box.
    for x in range(-BOX_LIMIT, BOX_LIMIT + 1):
        for y in range(-BOX_LIMIT, BOX_LIMIT + 1):
            total += 1
            if not identity_holds(x, y):
                violations += 1

    integer_pairs = total

    # 2. Modular instances over prime fields.
    modular_blocks = []
    for p in PRIMES:
        ok = 0
        bad = 0
        for _ in range(PAIRS_PER_PRIME):
            x = rng.randrange(p)
            y = rng.randrange(p)
            total += 1
            if identity_holds(x, y, p):
                ok += 1
            else:
                bad += 1
                violations += 1
        modular_blocks.append({
            "prime": p,
            "pairs": PAIRS_PER_PRIME,
            "passed": ok,
            "failed": bad,
        })

    result = {
        "task": "T-9029",
        "identity": "(x+y)^3 + (x-y)^3 = 2*x*(x^2 + 3*y^2)",
        "seed": SEED,
        "box_limit": BOX_LIMIT,
        "integer_pairs": integer_pairs,
        "integer_violations": sum(
            1 for x in range(-BOX_LIMIT, BOX_LIMIT + 1)
            for y in range(-BOX_LIMIT, BOX_LIMIT + 1)
            if not identity_holds(x, y)
        ),
        "modular_primes": len(PRIMES),
        "modular_pairs": len(PRIMES) * PAIRS_PER_PRIME,
        "modular_passed": sum(b["passed"] for b in modular_blocks),
        "modular_failed": sum(b["failed"] for b in modular_blocks),
        "total_checks": total,
        "total_violations": violations,
        "ok": violations == 0,
    }
    # Flat, scalar-valued JSON line (no nested objects in the emitted line).
    flat = {k: v for k, v in result.items()}
    print("ECDLP_RESULT_JSON " + json.dumps(flat, sort_keys=True))
    return 0 if violations == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

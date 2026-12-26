#!/usr/bin/env python3
"""
T-9703 (Wave R1080 Step 3): Deterministic pure-stdlib verifier for negation-equivariance
and exact discriminant correspondence 4*a^3 + 27*b^2 == (4 - A^2) / B^6.

Checks:
1. 6 prime-field families (p in {101, 131, 199, 257, 389, 509}), 100 random (A, B, y)
   triples each plus singular boundaries A in {2, p-2}:
   - montToSWY(B, -y) == -montToSWY(B, y) mod p
   - 4*a^3 + 27*b^2 == (4 - A^2)/B^6 mod p
   - nonsingularity iff A not in {2, p-2}
   - quadratic-twist scaling under B -> d*B (1/d^6)
   - exact j-invariant 256*(A^2-3)^3/(A^2-4) & B-twist invariance
   - j = 1728 factorization identity
2. Curve25519 (p = 2^255 - 19, A = 486662, B = 1) and Curve448 (p = 2^448 - 2^224 - 1,
   A = 156326, B = 1) including nontrivial twists B = d.
- Emits flat timing-free ECDLP_RESULT_JSON on last stdout line; timings on stderr only.
"""
import json
import random
import sys
import time

SEED = 9703


def sw_params(A: int, B: int, p: int):
    a = ((3 - A * A) * pow((3 * B * B) % p, -1, p)) % p
    b = ((2 * A * A * A - 9 * A) * pow((27 * B * B * B) % p, -1, p)) % p
    return a, b


def inner_disc(a: int, b: int, p: int) -> int:
    return (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p


def sw_j_inv(a: int, b: int, p: int) -> int:
    d = inner_disc(a, b, p)
    return (1728 * 4 * pow(a, 3, p) * pow(d, -1, p)) % p


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0
    triples_checked = 0
    singular_checked = 0
    twist_checked = 0
    j_checks = 0

    primes = [101, 131, 199, 257, 389, 509]
    for p in primes:
        # Singular boundary checks A = 2 and A = -2 mod p
        for A in (2, p - 2):
            for B in (1, 3, 7):
                a, b = sw_params(A, B, p)
                if inner_disc(a, b, p) != 0:
                    violations += 1
                singular_checked += 1

        for _ in range(100):
            A = rng.randrange(p)
            B = rng.randrange(1, p)
            y = rng.randrange(p)
            d = rng.randrange(1, p)

            # Negation equivariance
            invB = pow(B, -1, p)
            v_pos = (y * invB) % p
            v_neg = (((-y) % p) * invB) % p
            if v_neg != (-v_pos) % p:
                violations += 1

            # Exact discriminant identity
            a, b = sw_params(A, B, p)
            lhs = inner_disc(a, b, p)
            rhs = ((4 - A * A) * pow(B, -6, p)) % p
            if lhs != rhs:
                violations += 1
            if (lhs != 0) != (A not in (2, p - 2)):
                violations += 1
            triples_checked += 1

            # Twist scaling under B -> d*B
            at, bt = sw_params(A, (d * B) % p, p)
            lhs_t = inner_disc(at, bt, p)
            if lhs_t != (lhs * pow(d, -6, p)) % p:
                violations += 1
            twist_checked += 1

            # j-invariant formula & B-independence + j=1728 factorization
            if A not in (2, p - 2):
                j_sw = sw_j_inv(a, b, p)
                j_form = (256 * pow((A * A - 3) % p, 3, p) * pow((A * A - 4) % p, -1, p)) % p
                j_twist = sw_j_inv(at, bt, p)
                if j_sw != j_form or j_sw != j_twist:
                    violations += 1
                lhs_1728 = (256 * pow((A * A - 3) % p, 3, p) - 1728 * (A * A - 4)) % p
                rhs_1728 = (64 * A * A * pow((2 * A * A - 9) % p, 2, p)) % p
                if lhs_1728 != rhs_1728:
                    violations += 1
                j_checks += 1

    # Standard curves Curve25519 & Curve448
    std_curves = [
        ("Curve25519", (1 << 255) - 19, 486662, 1),
        ("Curve448", (1 << 448) - (1 << 224) - 1, 156326, 1),
    ]
    std_checked = 0
    for name, p, A, B in std_curves:
        a, b = sw_params(A, B, p)
        lhs = inner_disc(a, b, p)
        rhs = ((4 - A * A) * pow(B, -6, p)) % p
        if lhs != rhs or lhs == 0:
            violations += 1
        d = 17
        at, bt = sw_params(A, (d * B) % p, p)
        if inner_disc(at, bt, p) != (lhs * pow(d, -6, p)) % p:
            violations += 1
        if sw_j_inv(a, b, p) != sw_j_inv(at, bt, p):
            violations += 1
        std_checked += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] T-9703 verifier finished in {elapsed:.4f}s", file=sys.stderr)

    result = {
        "ok": violations == 0 and triples_checked == 600 and singular_checked == 36 and std_checked == 2,
        "seed": SEED,
        "violations": violations,
        "primes_checked": len(primes),
        "triples_checked": triples_checked,
        "singular_boundary_checks": singular_checked,
        "twist_scaling_checks": twist_checked,
        "j_invariant_checks": j_checks,
        "std_curves_checked": std_checked,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

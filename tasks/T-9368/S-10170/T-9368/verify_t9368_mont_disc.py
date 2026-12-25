#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9368 (ECDLP.R1069.H2):
Verifies exact Montgomery discriminant scaling -16*(4*a^3 + 27*b^2) == 16*(A^2 - 4)/B^6,
j-invariant invariance and B-independence, weight-6 twist scaling, singular A = +-2
boundaries, and j = 1728 locus across Curve25519, Curve448, and 5 prime-field families.
"""

import json
import sys
import time


def mont_to_sw(A: int, B: int, p: int):
    inv3 = pow(3, -1, p)
    inv27 = pow(27, -1, p)
    invB2 = pow((B * B) % p, -1, p)
    invB3 = pow((B * B * B) % p, -1, p)
    a = ((3 - A * A) * inv3 * invB2) % p
    b = ((2 * pow(A, 3, p) - 9 * A) * inv27 * invB3) % p
    return a, b


def sw_disc(a: int, b: int, p: int) -> int:
    return (-16 * (4 * pow(a, 3, p) + 27 * b * b)) % p


def mont_disc(A: int, B: int, p: int) -> int:
    return (16 * (A * A - 4) * pow(pow(B, 6, p), -1, p)) % p


def sw_j_inv(a: int, b: int, p: int) -> int:
    d = sw_disc(a, b, p)
    return (-1728 * pow(4 * a, 3, p) * pow(d, -1, p)) % p


def mont_j_inv(A: int, p: int) -> int:
    return (256 * pow(A * A - 3, 3, p) * pow((A * A - 4) % p, -1, p)) % p


def main():
    t0 = time.perf_counter()
    violations = 0
    disc_checks = 0
    j_checks = 0
    twist_checks = 0
    singular_checks = 0
    j1728_checks = 0

    # Named cryptographic curves: Curve25519 and Curve448
    named_curves = [
        ("Curve25519", (1 << 255) - 19, 486662, 1),
        ("Curve448", (1 << 448) - (1 << 224) - 1, 156326, 1),
    ]
    for name, p, A, B in named_curves:
        for d in [1, 2, 3, 5, 7, 11, 17, 42]:
            Bd = (B * d) % p
            a, b = mont_to_sw(A, Bd, p)
            ds = sw_disc(a, b, p)
            dm = mont_disc(A, Bd, p)
            if ds != dm or ds == 0:
                violations += 1
            disc_checks += 1
            js = sw_j_inv(a, b, p)
            jm = mont_j_inv(A, p)
            if js != jm:
                violations += 1
            j_checks += 1
            # Weight-6 scaling vs B=1
            a1, b1 = mont_to_sw(A, B, p)
            d1 = sw_disc(a1, b1, p)
            if ds != (d1 * pow(pow(d, 6, p), -1, p)) % p:
                violations += 1
            twist_checks += 1

    # 5 prime-field Montgomery families
    primes = [1009, 2003, 4001, 8009, 16001]
    for p in primes:
        # Singular boundaries A = 2 and A = -2
        for A_sing in (2, p - 2):
            for B in (1, 3, 7):
                a, b = mont_to_sw(A_sing, B, p)
                if sw_disc(a, b, p) != 0 or mont_disc(A_sing, B, p) != 0:
                    violations += 1
                singular_checks += 1

        # j = 1728 locus at A = 0
        a0, b0 = mont_to_sw(0, 5, p)
        if sw_j_inv(a0, b0, p) != 1728 % p or mont_j_inv(0, p) != 1728 % p:
            violations += 1
        j1728_checks += 1

        # General sweep of (A, B) pairs
        for idx in range(1, 51):
            A = (idx * 37 + 5) % p
            if A in (2, p - 2):
                continue
            B = (idx * 13 + 1) % (p - 1) + 1
            d = (idx * 7 + 2) % (p - 1) + 1
            a, b = mont_to_sw(A, B, p)
            ds = sw_disc(a, b, p)
            dm = mont_disc(A, B, p)
            if ds != dm or ds == 0:
                violations += 1
            disc_checks += 1
            if sw_j_inv(a, b, p) != mont_j_inv(A, p):
                violations += 1
            j_checks += 1
            # Twist scaling B -> d*B
            ad, bd = mont_to_sw(A, (d * B) % p, p)
            ds_d = sw_disc(ad, bd, p)
            if ds_d != (ds * pow(pow(d, 6, p), -1, p)) % p:
                violations += 1
            if sw_j_inv(ad, bd, p) != sw_j_inv(a, b, p):
                violations += 1
            twist_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9368_mont_disc.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9368",
        "named_curves_verified": ["Curve25519", "Curve448"],
        "prime_fields_tested": len(primes),
        "discriminant_scaling_checks": disc_checks,
        "j_invariant_checks": j_checks,
        "twist_scaling_checks": twist_checks,
        "singular_boundary_checks": singular_checks,
        "j1728_locus_checks": j1728_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()

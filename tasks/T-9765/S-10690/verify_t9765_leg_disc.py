#!/usr/bin/env python3
r"""
T-9765 (R1084 Step 2): Deterministic finite-field verifier for the exact
Legendre-to-short-Weierstrass discriminant identity:
    4 * legA(lam)^3 + 27 * legB(lam)^2 == -(lam^2 * (lam - 1)^2)
over F_p for primes p in {5, 7, 11, 13, 17, 101, 1009}.

Pure Python stdlib, deterministic, flat timing-free ECDLP_RESULT_JSON, 0 violations.
"""

import json
import sys
import time

PRIMES = (5, 7, 11, 13, 17, 101, 1009)


def leg_ab(lam: int, p: int):
    inv3 = pow(3, -1, p)
    inv27 = pow(27, -1, p)
    a = ((-lam * lam + lam - 1) * inv3) % p
    b = (-((lam + 1) * (2 * lam - 1) * (lam - 2)) * inv27) % p
    return a, b


def main():
    t0 = time.perf_counter()
    violations = 0
    disc_checks = 0
    nonsing_iff_checks = 0
    sym_checks = 0
    inv_scale_checks = 0
    j_checks = 0
    shift_checks = 0

    for p in PRIMES:
        assert p % 3 != 0
        inv3 = pow(3, -1, p)
        for lam in range(p):
            a, b = leg_ab(lam, p)
            lhs = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
            rhs = (-(lam * lam * (lam - 1) * (lam - 1))) % p
            disc_checks += 1
            if lhs != rhs:
                violations += 1

            # Nonsingularity equivalence: 4a^3 + 27b^2 != 0 <-> lam not in {0, 1}
            nonsing_iff_checks += 1
            if (lhs != 0) != (lam not in (0, 1)):
                violations += 1

            # Symmetry lam -> 1 - lam
            lam_s = (1 - lam) % p
            a_s, b_s = leg_ab(lam_s, p)
            sym_checks += 1
            if a_s != a or b_s != (-b) % p:
                violations += 1

            # Inversion scaling lam -> lam^-1 (for lam != 0)
            if lam != 0:
                lam_inv = pow(lam, -1, p)
                ai, bi = leg_ab(lam_inv, p)
                di = (4 * pow(ai, 3, p) + 27 * pow(bi, 2, p)) % p
                exp_di = (pow(lam_inv, 6, p) * lhs) % p
                inv_scale_checks += 1
                if di != exp_di:
                    violations += 1

            # Classical Legendre j-invariant (for lam not in {0, 1})
            if lam not in (0, 1):
                j_sw = (1728 * 4 * pow(a, 3, p) * pow(lhs, -1, p)) % p
                num = (256 * pow((lam * lam - lam + 1) % p, 3, p)) % p
                den = (lam * lam * (lam - 1) * (lam - 1)) % p
                j_leg = (num * pow(den, -1, p)) % p
                j_checks += 1
                if j_sw != j_leg:
                    violations += 1

        # Cross-check cubic shift identity on small primes exhaustively
        if p <= 17:
            for lam in range(p):
                a, b = leg_ab(lam, p)
                for x in range(p):
                    u = (x - (lam + 1) * inv3) % p
                    leg_rhs = (x * (x - 1) * (x - lam)) % p
                    sw_rhs = (u * u * u + a * u + b) % p
                    shift_checks += 1
                    if leg_rhs != sw_rhs:
                        violations += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"[verify_t9765_leg_disc] elapsed={elapsed:.4f}s\n")

    result = {
        "ok": violations == 0,
        "primes_tested": len(PRIMES),
        "disc_checks": disc_checks,
        "nonsing_iff_checks": nonsing_iff_checks,
        "sym_checks": sym_checks,
        "inv_scale_checks": inv_scale_checks,
        "j_checks": j_checks,
        "shift_checks": shift_checks,
        "violations": violations,
    }
    print(
        f"T-9765 Legendre discriminant verifier: primes={len(PRIMES)}, "
        f"disc={disc_checks}, nonsing_iff={nonsing_iff_checks}, sym={sym_checks}, "
        f"inv_scale={inv_scale_checks}, j={j_checks}, shift={shift_checks}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))
    sys.exit(0 if violations == 0 else 1)


if __name__ == "__main__":
    main()

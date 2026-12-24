#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7688: Short Weierstrass curve scaling and quadratic-twist j-invariance.

Exhaustively verifies over every prime p in {5, 7, 11, 13, 17, 19} and all nonsingular
short Weierstrass curves W: y^2 = x^3 + a x + b over F_p:
  1. General Weierstrass invariants b2, b4, b6, b8, c4, c6, Delta, and j match the
     short Weierstrass specialization formulas.
  2. For every nonzero u in F_p^*, scaling (a, b) -> (u^4 a, u^6 b) scales
     (b4, b6, b8, c4, c6, Delta) by (u^4, u^6, u^8, u^4, u^6, u^12), preserves
     nonsingularity (Delta != 0), and leaves j invariant.
  3. For every nonzero d in F_p^*, quadratic twisting (a, b) -> (d^2 a, d^3 b) scales
     (b4, b6, b8, c4, c6, Delta) by (d^2, d^3, d^4, d^2, d^3, d^6), preserves
     nonsingularity (Delta != 0), and leaves j invariant.

No named-curve parameters and no security/attack claims.
"""

import json


def general_invariants(a1: int, a2: int, a3: int, a4: int, a6: int, p: int):
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4) % p
    c4 = (b2 * b2 - 24 * b4) % p
    c6 = (-b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6) % p
    delta = (-b2 * b2 * b8 - 8 * pow(b4, 3, p) - 27 * b6 * b6 + 9 * b2 * b4 * b6) % p
    return b2, b4, b6, b8, c4, c6, delta


def main() -> None:
    primes = [5, 7, 11, 13, 17, 19]

    total_pairs = 0
    nonsingular_curves = 0
    singular_curves = 0
    scaling_checks = 0
    twist_checks = 0
    scale_eq_twist_sq_checks = 0
    violations = 0

    for p in primes:
        for a in range(p):
            for b in range(p):
                total_pairs += 1
                b2, b4, b6, b8, c4, c6, delta = general_invariants(0, 0, 0, a, b, p)

                # Short Weierstrass specialization formulas
                if b2 != 0:
                    violations += 1
                if b4 != (2 * a) % p:
                    violations += 1
                if b6 != (4 * b) % p:
                    violations += 1
                if b8 != (-a * a) % p:
                    violations += 1
                if c4 != (-48 * a) % p:
                    violations += 1
                if c6 != (-864 * b) % p:
                    violations += 1
                disc_inner = (4 * pow(a, 3, p) + 27 * b * b) % p
                if delta != (-16 * disc_inner) % p:
                    violations += 1

                if delta == 0:
                    singular_curves += 1
                    # Verify scaling and twist preserve singularity as well
                    for factor in range(1, p):
                        as_ = (pow(factor, 4, p) * a) % p
                        bs_ = (pow(factor, 6, p) * b) % p
                        if general_invariants(0, 0, 0, as_, bs_, p)[6] != 0:
                            violations += 1
                        at_ = (pow(factor, 2, p) * a) % p
                        bt_ = (pow(factor, 3, p) * b) % p
                        if general_invariants(0, 0, 0, at_, bt_, p)[6] != 0:
                            violations += 1
                    continue

                nonsingular_curves += 1
                j_val = (pow(c4, 3, p) * pow(delta, -1, p)) % p
                j_short = (1728 * 4 * pow(a, 3, p) * pow(disc_inner, -1, p)) % p
                if j_val != j_short:
                    violations += 1

                # (1) Scaling (a, b) -> (u^4 a, u^6 b) for all u in F_p^*
                for u in range(1, p):
                    scaling_checks += 1
                    u2 = (u * u) % p
                    u4 = (u2 * u2) % p
                    u6 = (u4 * u2) % p
                    u8 = (u4 * u4) % p
                    u12 = (u6 * u6) % p
                    as_ = (u4 * a) % p
                    bs_ = (u6 * b) % p
                    sb2, sb4, sb6, sb8, sc4, sc6, sdelta = general_invariants(0, 0, 0, as_, bs_, p)
                    if (
                        sb2 != 0
                        or sb4 != (u4 * b4) % p
                        or sb6 != (u6 * b6) % p
                        or sb8 != (u8 * b8) % p
                        or sc4 != (u4 * c4) % p
                        or sc6 != (u6 * c6) % p
                        or sdelta != (u12 * delta) % p
                        or sdelta == 0
                    ):
                        violations += 1
                    else:
                        sj = (pow(sc4, 3, p) * pow(sdelta, -1, p)) % p
                        if sj != j_val:
                            violations += 1

                    # Scaling by u equals quadratic twist by d = u^2
                    scale_eq_twist_sq_checks += 1
                    if as_ != (pow(u2, 2, p) * a) % p or bs_ != (pow(u2, 3, p) * b) % p:
                        violations += 1

                # (2) Quadratic twist (a, b) -> (d^2 a, d^3 b) for all d in F_p^*
                for d in range(1, p):
                    twist_checks += 1
                    d2 = (d * d) % p
                    d3 = (d2 * d) % p
                    d4 = (d2 * d2) % p
                    d6 = (d3 * d3) % p
                    at_ = (d2 * a) % p
                    bt_ = (d3 * b) % p
                    tb2, tb4, tb6, tb8, tc4, tc6, tdelta = general_invariants(0, 0, 0, at_, bt_, p)
                    if (
                        tb2 != 0
                        or tb4 != (d2 * b4) % p
                        or tb6 != (d3 * b6) % p
                        or tb8 != (d4 * b8) % p
                        or tc4 != (d2 * c4) % p
                        or tc6 != (d3 * c6) % p
                        or tdelta != (d6 * delta) % p
                        or tdelta == 0
                    ):
                        violations += 1
                    else:
                        tj = (pow(tc4, 3, p) * pow(tdelta, -1, p)) % p
                        if tj != j_val:
                            violations += 1

    result = {
        "ok": violations == 0,
        "primes_tested": len(primes),
        "total_pairs": total_pairs,
        "nonsingular_curves": nonsingular_curves,
        "singular_curves": singular_curves,
        "scaling_checks": scaling_checks,
        "twist_checks": twist_checks,
        "scale_eq_twist_sq_checks": scale_eq_twist_sq_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-7687:
Short Weierstrass b-invariants, c4, c6, discriminant Delta, and j-invariant formulas
and j=0 / j=1728 specializations across all nonsingular curves over primes
p in {5, 7, 11, 13, 17, 19, 23}.

No named-curve parameters and no security/attack claim.
"""

import json


def general_invariants(a1, a2, a3, a4, a6, p):
    """General Weierstrass curve invariants (matching Mathlib WeierstrassCurve)."""
    b2 = (a1 * a1 + 4 * a2) % p
    b4 = (2 * a4 + a1 * a3) % p
    b6 = (a3 * a3 + 4 * a6) % p
    b8 = (a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4) % p
    c4 = (b2 * b2 - 24 * b4) % p
    c6 = (-b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6) % p
    delta = (-b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6) % p
    return b2, b4, b6, b8, c4, c6, delta


def main():
    primes = [5, 7, 11, 13, 17, 19, 23]

    violations = 0
    total_pairs_checked = 0
    nonsingular_curves_checked = 0
    j0_curves_checked = 0
    j1728_curves_checked = 0
    syzygy_checks = 0

    for p in primes:
        for a in range(p):
            for b in range(p):
                total_pairs_checked += 1
                b2, b4, b6, b8, c4, c6, delta = general_invariants(0, 0, 0, a, b, p)
                # Check all 7 specialized formulas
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
                if delta != (-16 * (4 * a * a * a + 27 * b * b)) % p:
                    violations += 1
                syzygy_checks += 1
                if (c4 * c4 * c4 - c6 * c6) % p != (1728 * delta) % p:
                    violations += 1

                if delta == 0:
                    continue
                nonsingular_curves_checked += 1
                # General j-invariant from Mathlib definition c4^3 / Delta
                j_def = (pow(c4, 3, p) * pow(delta, -1, p)) % p
                # Short Weierstrass j-invariant formula 1728*(4a^3)/(4a^3 + 27b^2)
                den = (4 * a * a * a + 27 * b * b) % p
                j_short = (1728 * 4 * a * a * a * pow(den, -1, p)) % p
                if j_def != j_short:
                    violations += 1

                # Specializations and iff characterizations (char p >= 5 => 2 != 0, 3 != 0)
                if a == 0:
                    j0_curves_checked += 1
                    if j_def != 0:
                        violations += 1
                elif j_def == 0:
                    violations += 1

                if b == 0:
                    j1728_curves_checked += 1
                    if j_def != 1728 % p:
                        violations += 1
                elif j_def == 1728 % p:
                    violations += 1

    result = {
        "ok": violations == 0,
        "violations": violations,
        "primes_tested": len(primes),
        "total_pairs_checked": total_pairs_checked,
        "nonsingular_curves_checked": nonsingular_curves_checked,
        "j0_curves_checked": j0_curves_checked,
        "j1728_curves_checked": j1728_curves_checked,
        "syzygy_checks": syzygy_checks,
        "named_curve_parameters_used": False,
        "no_security_or_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

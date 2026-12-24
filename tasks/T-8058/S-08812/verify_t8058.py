#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8058 (BLS12 G1 cofactor/norm/Phi12).

Checks the BLS12 polynomial identities over integer z values and the actual
BLS12-381 parameter z = -0xd201000000010000; emits flat timing-free scalar
ECDLP_RESULT_JSON.  No named curves/ECDLP complexity claim.
"""
import json


def blsR(z):
    return z ** 4 - z ** 2 + 1


def blsT(z):
    return z + 1


def blsP3(z):
    return 3 * z + (z - 1) ** 2 * blsR(z)


def blsH1Num(z):
    return (z - 1) ** 2


def blsV3(z):
    return (z - 1) * (2 * z * z - 1)


def main():
    violations = 0
    order_checks = norm_checks = phi12_checks = eig_checks = 0
    for z in range(-50, 51):
        if blsP3(z) + 3 - 3 * blsT(z) != blsH1Num(z) * blsR(z):
            violations += 1
        order_checks += 1
        if 4 * blsP3(z) != 3 * blsT(z) ** 2 + blsV3(z) ** 2:
            violations += 1
        norm_checks += 1
        val = blsP3(z) ** 4 - 9 * blsP3(z) ** 2 + 81
        if val % blsR(z) != 0:
            violations += 1
        phi12_checks += 1
        if (z * z - 1) ** 2 + (z * z - 1) + 1 != blsR(z):
            violations += 1
        eig_checks += 1
    # BLS12-381 concrete z
    z = -0xD201000000010000
    # Check divisibility of 3*p by 3 and of h1 etc for admissible z=1 mod3
    admissible = (z - 1) % 3 == 0
    p = blsP3(z) // 3
    h1 = blsH1Num(z) // 3
    v = blsV3(z) // 3
    r = blsR(z)
    t = blsT(z)
    actual_ok = (
        admissible
        and blsP3(z) == 3 * p
        and blsH1Num(z) == 3 * h1
        and blsV3(z) == 3 * v
        and p + 1 - t == h1 * r
        and 4 * p == t * t + 3 * v * v
        and (p ** 4 - p ** 2 + 1) % r == 0
        and (z * z - 1) ** 2 + (z * z - 1) + 1 == r
    )
    if not actual_ok:
        violations += 1
    out = {
        "task": "T-8058",
        "ok": violations == 0 and actual_ok,
        "violations": violations,
        "z_range_tested": "-50..50",
        "order_factor_checks": order_checks,
        "cm_norm_checks": norm_checks,
        "phi12_div_checks": phi12_checks,
        "eigenvalue_checks": eig_checks,
        "bls12_381_z_admissible": admissible,
        "bls12_381_p_bits": p.bit_length(),
        "bls12_381_r_bits": r.bit_length(),
        "bls12_381_identities_ok": actual_ok,
        "named_curve_parameters_used": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8058 BLS12 G1 cofactor/norm/Phi12 verifier: integer family + BLS12-381 z.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

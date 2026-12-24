#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7933 (Hasse-Frobenius.1).

Checks exact integer Lucas-Frobenius trace recurrence values and the
F_{p^2}, F_{p^3}, F_{p^4} order factorizations, Hasse positivity, and the
twist-product bound over small synthetic integer ranges.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves and no
ECDLP complexity/security claim.
"""
import json
import math


def frob_trace_table(p: int, t: int, mmax: int = 4):
    # T_0=2, T_1=t, T_{m}=t*T_{m-1}-p*T_{m-2}
    tr = [2, t]
    for _ in range(2, mmax + 1):
        tr.append(t * tr[-1] - p * tr[-2])
    return tr


def main():
    violations = 0
    recurrence_checks = 0
    hasse_positivity_checks = 0
    twist_bound_checks = 0
    ext2_checks = 0
    ext3_checks = 0
    ext4_checks = 0

    # Exhaustive small p and t inside Hasse interval.
    for p in range(2, 101):
        bound = math.isqrt(4 * p)
        for t in range(-bound, bound + 1):
            if t * t > 4 * p:
                continue
            tr = frob_trace_table(p, t, 4)
            # Closed forms for T_2, T_3, T_4
            if tr[2] != t * t - 2 * p:
                violations += 1
            if tr[3] != t ** 3 - 3 * p * t:
                violations += 1
            if tr[4] != t ** 4 - 4 * p * t * t + 2 * p * p:
                violations += 1
            recurrence_checks += 1

            if not (p + 1 - t > 0):
                violations += 1
            hasse_positivity_checks += 1

            prod = (p + 1 - t) * (p + 1 + t)
            if not (prod == (p + 1) ** 2 - t * t
                    and (p - 1) ** 2 <= prod <= (p + 1) ** 2):
                violations += 1
            twist_bound_checks += 1

            # Extension order factorizations.
            n2 = p * p + 1 - tr[2]
            if n2 != (p + 1 - t) * (p + 1 + t):
                violations += 1
            ext2_checks += 1

            n3 = p ** 3 + 1 - tr[3]
            if n3 != (p + 1 - t) * (p * p + p * t + t * t + t - p + 1):
                violations += 1
            ext3_checks += 1

            n4 = p ** 4 + 1 - tr[4]
            if n4 != (p * p + 1 - tr[2]) * (p * p + 1 + tr[2]):
                violations += 1
            if n4 != (p + 1 - t) * (p + 1 + t) * (p * p + 1 + t * t - 2 * p):
                violations += 1
            ext4_checks += 1

    out = {
        "ok": violations == 0,
        "violations": violations,
        "small_p_max": 100,
        "recurrence_checks": recurrence_checks,
        "hasse_positivity_checks": hasse_positivity_checks,
        "twist_product_bound_checks": twist_bound_checks,
        "ext2_order_factor_checks": ext2_checks,
        "ext3_order_factor_checks": ext3_checks,
        "ext4_order_factor_checks": ext4_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("Hasse-Frobenius verifier: synthetic small integer Hasse ranges only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

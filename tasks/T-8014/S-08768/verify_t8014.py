#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8014 (j=0 4-torsion polynomial).

Checks on synthetic small prime fields:
  1. P_4(b,x) = (x^3+10b)^2 - 3(6b)^2 = x^6 + 20 b x^3 - 8b^2;
  2. doubling numerator identity (x^4-8bx)^3 + b(4(x^3+b))^3 = P_4(b,x)^2;
  3. CM cube-root invariance P_4(b, zeta*x) = P_4(b,x) for zeta^3=1;
  4. whenever P_4(b,x)=0 and y^2=x^3+b,
     (x^4-8bx)^3 = -b(4y^2)^3.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json


def p4(b, x, p):
    return (pow(x, 3, p) + 10 * b) % p


def main():
    violations = 0
    primes = [101, 257, 509, 1009, 2053]
    complete_checks = dbl_square_checks = cm_checks = torsion_checks = 0
    for p in primes:
        # Find a nontrivial cube root of unity zeta mod p where available.
        zeta = None
        for z in range(2, p):
            if pow(z, 3, p) == 1 and z != 1:
                zeta = z
                break
        for b in [1, 2, 3, 5, p - 1]:
            for x in [0, 1, 2, 3, 5, 7, p // 2, p - 1]:
                val = (pow((pow(x, 3, p) + 10 * b) % p, 2, p) - 3 * pow((6 * b) % p, 2, p)) % p
                expanded = (pow(x, 6, p) + 20 * b * pow(x, 3, p) - 8 * b * b) % p
                complete_checks += 1
                if val != expanded:
                    violations += 1
                num = (pow(x, 4, p) - 8 * b * x) % p
                four_rhs = (4 * ((pow(x, 3, p) + b) % p)) % p
                lhs = (pow(num, 3, p) + b * pow(four_rhs, 3, p)) % p
                rhs = pow(val, 2, p)
                dbl_square_checks += 1
                if lhs != rhs:
                    violations += 1
                if zeta is not None:
                    zx = (zeta * x) % p
                    val_z = (pow((pow(zx, 3, p) + 10 * b) % p, 2, p) -
                             3 * pow((6 * b) % p, 2, p)) % p
                    cm_checks += 1
                    if val_z != val:
                        violations += 1
                if val == 0:
                    # Find y with y^2 = x^3+b if possible and check torsion identity.
                    rhs_y = (pow(x, 3, p) + b) % p
                    # Legendre symbol via pow
                    if rhs_y == 0:
                        y = 0
                    elif pow(rhs_y, (p - 1) // 2, p) == 1:
                        # p%4 vary; small brute find y
                        y = None
                        for cand in range(p):
                            if (cand * cand) % p == rhs_y:
                                y = cand
                                break
                    else:
                        continue
                    if y is None:
                        continue
                    torsion_checks += 1
                    if (pow(num, 3, p) + b * pow((4 * ((y * y) % p)) % p, 3, p)) % p != 0:
                        violations += 1
                    else:
                        target = (-b * pow((4 * y * y) % p, 3, p)) % p
                        if pow(num, 3, p) != target:
                            violations += 1
        # Search all x for actual P_4 roots and test the doubling numerator identity.
        for b in [1, 2, 3]:
            for x in range(p):
                val = (pow((pow(x, 3, p) + 10 * b) % p, 2, p) -
                       3 * pow((6 * b) % p, 2, p)) % p
                if val != 0:
                    continue
                rhs_y = (pow(x, 3, p) + b) % p
                y = None
                if rhs_y == 0:
                    y = 0
                elif pow(rhs_y, (p - 1) // 2, p) == 1:
                    for cand in range(p):
                        if (cand * cand) % p == rhs_y:
                            y = cand
                            break
                if y is None:
                    continue
                torsion_checks += 1
                num = (pow(x, 4, p) - 8 * b * x) % p
                target = (-b * pow((4 * y * y) % p, 3, p)) % p
                if pow(num, 3, p) != target:
                    violations += 1
    out = {
        "task": "T-8014",
        "ok": violations == 0 and complete_checks > 0,
        "violations": violations,
        "primes_checked": len(primes),
        "complete_square_checks": complete_checks,
        "doubling_p4_square_checks": dbl_square_checks,
        "cm_invariance_checks": cm_checks,
        "p4_zero_doubling_checks": torsion_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8014 j=0 4-torsion verifier: synthetic small prime fields only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

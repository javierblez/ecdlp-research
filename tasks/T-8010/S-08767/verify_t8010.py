#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8010 (Montgomery REDC algebra).

Checks integer Montgomery REDC identities on synthetic small odd primes p and
radices R (coprime to p) with RInv = R^{-1} mod p:
  1. exact division R * ((t + m*p)/R) = t + m*p;
  2. REDC congruence u*R = t (mod p);
  3. range 0 <= u < 2p for 0 <= t < p*R and 0 <= m < R;
  4. Montgomery-domain multiplication aBar*bBar -> a*b*R (mod p);
  5. exit round-trip (u R = aBar and aBar = aR) -> u = a (mod p).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import json
import math


def main():
    violations = 0
    primes = [101, 257, 509, 1009, 2053]
    radices = [2, 4, 8, 16, 256]
    div_checks = mod_checks = range_checks = mul_checks = exit_checks = 0
    for p in primes:
        for R in radices:
            if math.gcd(p, R) != 1:
                violations += 1
                continue
            Rinv = pow(R, -1, p)
            if (R * Rinv - 1) % p != 0:
                violations += 1
            for m in [0, 1, 2, R // 2, R - 1]:
                if not (0 <= m < R):
                    continue
                for t in [0, 1, p - 1, p, p * R - 1, (m * p + 7) % (p * R)]:
                    if not (0 <= t < p * R):
                        continue
                    total = t + m * p
                    if total % R != 0:
                        continue
                    u = total // R
                    div_checks += 1
                    if R * u != total:
                        violations += 1
                    mod_checks += 1
                    if (u * R - t) % p != 0:
                        violations += 1
                    range_checks += 1
                    if not (0 <= u < 2 * p):
                        violations += 1
            for a in [1, 2, 3, p // 3, p - 1]:
                for b in [1, 5, p // 2, p - 2]:
                    aBar = (a * R) % p
                    bBar = (b * R) % p
                    t = aBar * bBar
                    # choose m in [0,R) so R | t + m*p
                    p_inv_R = pow(p, -1, R)
                    m = (-t * p_inv_R) % R
                    total = t + m * p
                    if total % R != 0:
                        violations += 1
                        p4 = None
                    else:
                        u = total // R
                        mul_checks += 1
                        if (u - a * b * R) % p != 0:
                            violations += 1
                    for aa in [1, 2, p // 2, p - 1]:
                        aBar2 = (aa * R) % p
                        p_inv_R = pow(p, -1, R)
                        m2 = (-aBar2 * p_inv_R) % R
                        tot2 = aBar2 + m2 * p
                        if tot2 % R != 0:
                            violations += 1
                            continue
                        u2 = tot2 // R
                        exit_checks += 1
                        if (u2 - aa) % p != 0:
                            violations += 1
    out = {
        "task": "T-8010",
        "ok": violations == 0 and div_checks > 0 and mul_checks > 0,
        "violations": violations,
        "primes_checked": len(primes),
        "radices_checked": len(radices),
        "redc_div_R_checks": div_checks,
        "redc_mod_p_checks": mod_checks,
        "redc_range_checks": range_checks,
        "domain_mul_checks": mul_checks,
        "exit_roundtrip_checks": exit_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8010 Montgomery REDC algebra verifier: synthetic small moduli only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8088:
Granger-Scott unitary cyclotomic squaring and norm preservation.

Over p = 1000003 (p == 3 mod 4), work in F_{p^2} = F_p[i]/(i^2 + 1) so v = -1.
Generate 50 deterministic unitary elements a + b i (a^2 + b^2 = 1) and compare
textbook quadratic squaring against unitary squaring using only a^2 and a*b:
  (a + b i)^2 = (a^2 - b^2) + 2ab i = (2a^2 - 1) + (2ab) i,
check norm preservation (2a^2 - 1)^2 + (2ab)^2 = 1, and
2ab = (a+b)^2 - a^2 - b^2.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No named curves/ECDLP claim.
"""
import hashlib
import json


P = 1000003
V = P - 1  # v = -1 mod p


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def main():
    violations = 0
    if not is_prime(P):
        violations += 1
    if P % 4 != 3:
        violations += 1
    if pow(V, (P - 1) // 2, P) != P - 1:
        violations += 1

    elements_tested = 0
    textbook_matches = 0
    unitary_matches = 0
    norm_preserved = 0
    norm_sum_checks = 0
    cross_identity_checks = 0

    idx = 0
    while elements_tested < 50:
        h = int.from_bytes(
            hashlib.sha256(f"T-8088:unitary:{idx}".encode()).digest(), "big")
        idx += 1
        t = h % P
        den = (1 + t * t) % P
        if den == 0:
            violations += 1
            continue
        inv_den = pow(den, -1, P)
        a = ((1 - t * t) * inv_den) % P
        b = ((2 * t) * inv_den) % P
        if (a * a + b * b) % P != 1:
            violations += 1
            continue

        # Textbook quadratic squaring in F_{p^2} = F_p[i]/(i^2+1)
        real_text = (a * a - b * b) % P
        imag_text = (2 * a * b) % P

        # Unitary squaring using only a^2 and a*b
        real_uni = (2 * a * a - 1) % P
        imag_uni = (2 * a * b) % P

        if real_text == real_uni and imag_text == imag_uni:
            textbook_matches += 1
        else:
            violations += 1
        if (a * a + V * b * b) % P == (2 * a * a - 1) % P:
            unitary_matches += 1
        else:
            violations += 1
        if (real_text * real_text - V * imag_text * imag_text) % P == 1:
            norm_preserved += 1
        else:
            violations += 1
        if (real_uni * real_uni - V * imag_uni * imag_uni) % P == 1:
            norm_sum_checks += 1
        else:
            violations += 1
        if (2 * a * b) % P == ((a + b) * (a + b) - a * a - b * b) % P:
            cross_identity_checks += 1
        else:
            violations += 1
        elements_tested += 1

    out = {
        "task": "T-8088",
        "ok": violations == 0 and elements_tested == 50,
        "violations": violations,
        "p": P,
        "v": V,
        "p_mod4": P % 4,
        "elements_tested": elements_tested,
        "textbook_quadratic_squaring_matches": textbook_matches,
        "unitary_squaring_matches": unitary_matches,
        "unitary_norm_preserved_checks": norm_preserved,
        "norm_sum_identity_checks": norm_sum_checks,
        "cross_identity_checks": cross_identity_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8088 Granger-Scott unitary squaring verifier: synthetic prime field only.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

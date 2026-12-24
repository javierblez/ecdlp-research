#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7997 (RFC 9380 Simplified-SWU master identity & opposite-Legendre coverage).

Verifies:
  1. Exhaustively across 5 synthetic prime curves (p in {101, 107, 127, 251, 503}) with
     non-square Z and nonzero A, B:
     - All u in F_p with t^2 + t != 0 (t = Z*u^2):
       * Master identity: g(x2) == t^3 * g(x1) == Z * (Z*u^3)^2 * g(x1) (mod p)
       * Projective rational identity: (-B*(t^2+t+1)) / (A*(t^2+t)) == -(B/A)*(1 + (t^2+t)^{-1})
       * Opposite Legendre character: chi(g(x1)) * chi(g(x2)) == -1 whenever g(x1) != 0
       * 100% square coverage: at least one of g(x1), g(x2) is a square in F_p -> yields valid curve point!
     - Exceptional inputs (t^2 + t == 0 <-> t == 0 or t == -1):
       * Verifies exact iff classification t*(t+1) == 0 <-> t == 0 or t == -1 across all F_p
       * Verifies fallback x1_exc = B / (Z * A) avoids division by zero and yields a valid curve point
         when g(B/(Z*A)) is a square (RFC 9380 admissibility condition on Z).
  2. Live algebraic check on the RFC 9380 secp256k1 3-isogenous curve E' (A' != 0, B' = 1771, Z = -11)
     across 20 deterministic inputs u (including u = 0 exceptional fallback): 100% map to points on E'.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def is_square(a, p):
    return legendre(a, p) >= 0


def swu_g(A, B, x, p):
    return (pow(x, 3, p) + A * x + B) % p


def main():
    violations = 0
    primes = [101, 107, 127, 251, 503]
    master_checks = 0
    cubic_checks = 0
    opp_legendre_checks = 0
    coverage_checks = 0
    exceptional_iff_checks = 0
    exceptional_fallback_checks = 0

    for p in primes:
        # Pick valid RFC 9380 parameters (A, B, Z) for this prime p:
        # A != 0, B != 0, 4A^3 + 27B^2 != 0, Z non-square, g(B/(Z*A)) a square in F_p
        A, B = 3, 5
        while (4 * A**3 + 27 * B**2) % p == 0:
            B += 1
        Z = None
        for cand in range(2, p):
            if legendre(cand, p) == -1:
                x_exc = (B * pow((cand * A) % p, -1, p)) % p
                if is_square(swu_g(A, B, x_exc, p), p):
                    Z = cand
                    break
        if Z is None:
            violations += 1
            continue

        # Verify exact iff classification t*(t+1) == 0 <-> t == 0 or t == -1 over all t in F_p
        for t in range(p):
            exceptional_iff_checks += 1
            lhs = (t * (t + 1)) % p == 0
            rhs = (t == 0) or (t == p - 1)
            if lhs != rhs or (((t * t + t) % p == 0) != rhs):
                violations += 1

        # Sweep all u in F_p
        invA = pow(A, -1, p)
        for u in range(p):
            t = (Z * u * u) % p
            denom = (t * t + t) % p
            if denom == 0:
                if t not in (0, p - 1):
                    violations += 1
                x_exc = (B * pow((Z * A) % p, -1, p)) % p
                if is_square(swu_g(A, B, x_exc, p), p):
                    exceptional_fallback_checks += 1
                else:
                    violations += 1
                continue

            inv_denom = pow(denom, -1, p)
            x1 = ((-B * invA) * (1 + inv_denom)) % p
            x1_proj = ((-B * (denom + 1)) * pow((A * denom) % p, -1, p)) % p
            x2 = (t * x1) % p

            g1 = swu_g(A, B, x1, p)
            g2 = swu_g(A, B, x2, p)

            # 1. Master identity & projective identity
            if x1 == x1_proj and g2 == (pow(t, 3, p) * g1) % p:
                master_checks += 1
            else:
                violations += 1

            # 2. Cubic scaling g(x2) == Z * (Z*u^3)^2 * g(x1)
            zu3 = (Z * pow(u, 3, p)) % p
            if g2 == (Z * zu3 * zu3 * g1) % p:
                cubic_checks += 1
            else:
                violations += 1

            # 3. Opposite Legendre character when g1 != 0
            if g1 != 0:
                l1 = legendre(g1, p)
                l2 = legendre(g2, p)
                if l1 * l2 == -1 and l2 == -l1:
                    opp_legendre_checks += 1
                else:
                    violations += 1

            # 4. Guaranteed square coverage
            if is_square(g1, p) or is_square(g2, p):
                coverage_checks += 1
            else:
                violations += 1

    # 5. Live check on RFC 9380 secp256k1 3-isogenous curve E': y^2 = x^3 + A'*x + B'
    P_SEC = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
    A_ISO = 0x3F8731ABDD661ADCA08A5558F0F5D272E953D363CB6F0E5D405447C01A444533
    B_ISO = 1771
    Z_ISO = (-11) % P_SEC
    assert legendre(Z_ISO, P_SEC) == -1

    secp_iso_checks = 0
    for idx in range(20):
        if idx == 0:
            u = 0  # test exceptional fallback t = 0
        else:
            u = int.from_bytes(hashlib.sha256(f"T-7997:secp:{idx}".encode()).digest(), "big") % P_SEC
        t = (Z_ISO * u * u) % P_SEC
        denom = (t * t + t) % P_SEC
        if denom == 0:
            x_sel = (B_ISO * pow((Z_ISO * A_ISO) % P_SEC, -1, P_SEC)) % P_SEC
            g_sel = swu_g(A_ISO, B_ISO, x_sel, P_SEC)
            y = pow(g_sel, (P_SEC + 1) // 4, P_SEC)
            if (y * y) % P_SEC == g_sel:
                secp_iso_checks += 1
            else:
                violations += 1
        else:
            x1 = ((-B_ISO * (denom + 1)) * pow((A_ISO * denom) % P_SEC, -1, P_SEC)) % P_SEC
            x2 = (t * x1) % P_SEC
            g1 = swu_g(A_ISO, B_ISO, x1, P_SEC)
            g2 = swu_g(A_ISO, B_ISO, x2, P_SEC)
            if g2 != (pow(t, 3, P_SEC) * g1) % P_SEC:
                violations += 1
            x_sel, g_sel = (x1, g1) if is_square(g1, P_SEC) else (x2, g2)
            y = pow(g_sel, (P_SEC + 1) // 4, P_SEC)
            if (y * y) % P_SEC == g_sel:
                secp_iso_checks += 1
            else:
                violations += 1

    out = {
        "task": "T-7997",
        "ok": violations == 0,
        "violations": violations,
        "primes_checked": len(primes),
        "small_primes": "101,107,127,251,503",
        "master_identity_checks": master_checks,
        "cubic_scaling_checks": cubic_checks,
        "opposite_legendre_checks": opp_legendre_checks,
        "square_coverage_checks": coverage_checks,
        "exceptional_iff_checks": exceptional_iff_checks,
        "exceptional_fallback_checks": exceptional_fallback_checks,
        "rfc9380_secp256k1_iso_checks": secp_iso_checks,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7997 Simplified-SWU verifier: master={master_checks}, opp_leg={opp_legendre_checks}, "
        f"coverage={coverage_checks}, exc_iff={exceptional_iff_checks}, "
        f"exc_fallback={exceptional_fallback_checks}, secp_iso={secp_iso_checks}/20, violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

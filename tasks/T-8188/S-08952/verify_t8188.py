#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8188 (ECDLP.R357.H1):
Quadratic twist discriminant scaling Delta' = d^6*Delta and j-invariant invariance.

Checks quadratic twists of NIST P-256, secp256k1, and Curve25519 (short
Weierstrass form y^2 = x^3 + a*x + b over F_p with a = 1 - A^2/3,
b = 2*A^3/27 - A/3 for the Montgomery Curve25519 A = 486662):
  1. non-residue d exists and Delta = -16*(4a^3+27b^2) is nonzero;
  2. a'=a*d^2, b'=b*d^3 satisfy Delta(a',b') = d^6*Delta(a,b) mod p;
  3. j(a',b') = j(a,b) via cleared cross-multiplication
     4*a'^3*(4a^3+27b^2) = 4*a^3*(4a'^3+27b'^2) mod p.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import json

CURVES = [
    (
        "NIST-P256",
        0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF,
        0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFC,
        0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B,
    ),
    (
        "secp256k1",
        0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F,
        0,
        7,
    ),
]


def is_probable_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def find_nonresidue(p):
    d = 2
    while legendre(d, p) != -1:
        d += 1
    return d


def curve25519_weierstrass():
    p = (1 << 255) - 19
    A = 486662
    inv3 = pow(3, -1, p)
    inv27 = pow(27, -1, p)
    a = (1 - (A * A % p) * inv3) % p
    b = (2 * pow(A, 3, p) * inv27 - A * inv3) % p
    return ("Curve25519-Weierstrass", p, a, b)


def check_twist(name, p, a, b):
    violations = 0
    p_prime = is_probable_prime(p)
    disc = (-16 * (4 * pow(a, 3, p) + 27 * pow(b, 2, p))) % p
    d = find_nonresidue(p)
    nonresidue_ok = legendre(d, p) == -1 and d % p != 0
    a_tw = (a * d * d) % p
    b_tw = (b * pow(d, 3, p)) % p
    disc_tw = (-16 * (4 * pow(a_tw, 3, p) + 27 * pow(b_tw, 2, p))) % p
    disc_scaling_ok = disc_tw == (pow(d, 6, p) * disc) % p
    cleared_lhs = (4 * pow(a_tw, 3, p) * (4 * pow(a, 3, p) + 27 * pow(b, 2, p))) % p
    cleared_rhs = (4 * pow(a, 3, p) * (4 * pow(a_tw, 3, p) + 27 * pow(b_tw, 2, p))) % p
    j_equal = cleared_lhs == cleared_rhs and disc != 0 and disc_tw != 0
    if not (p_prime and nonresidue_ok and disc != 0 and disc_scaling_ok and j_equal):
        violations += 1
    return {
        "disc_scaling_ok": disc_scaling_ok,
        "j_equal_ok": j_equal,
        "nonzero_disc_ok": disc != 0 and disc_tw != 0,
        "nonresidue_ok": nonresidue_ok,
        "violations": violations,
    }


def main():
    curves = CURVES + [curve25519_weierstrass()]
    total_violations = 0
    disc_ok = 0
    j_ok = 0
    nz_ok = 0
    nr_ok = 0
    for name, p, a, b in curves:
        res = check_twist(name, p, a, b)
        total_violations += res["violations"]
        disc_ok += int(res["disc_scaling_ok"])
        j_ok += int(res["j_equal_ok"])
        nz_ok += int(res["nonzero_disc_ok"])
        nr_ok += int(res["nonresidue_ok"])
    out = {
        "task": "T-8188",
        "ok": total_violations == 0 and disc_ok == len(curves) and j_ok == len(curves),
        "violations": total_violations,
        "curves_tested": len(curves),
        "disc_scaling_ok": disc_ok,
        "j_invariant_equal_ok": j_ok,
        "nonzero_discriminants_ok": nz_ok,
        "nonresidue_selection_ok": nr_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print("T-8188 quadratic twist discriminant/j-invariant verifier: P-256, secp256k1, Curve25519.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

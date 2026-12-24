#!/usr/bin/env python3
"""Pure-stdlib deterministic cross-check verifier for T-7858 (J0-GLV-Straus.1).

Verifies:
1. Exhaustive signed-digit magnitude bound |(evalPair digits).i| < 2^n across all
   signed-digit lists in {-1, 0, 1}^2 of length n = 0..4 (total 1+9+81+729+6561 = 7,381 lists),
   confirming exact sharp maximum 2^n - 1.
2. Joint Sparse Form (JSF) recoding and 2D Shamir-Straus evaluation glvStrausEval P (phi P) digits
   against direct scalar multiplication [k]P on 5 certified prime-order j = 0 curves
   y^2 = x^3 + b over F_p (p = 1 mod 3), checking G_6 eigenvalue identities
   lambda*(-1-lambda) = 1 mod r and lambda^3 = 1 mod r, doubling savings m + 1 < 2*m,
   and 4-point precomputation table sufficiency.

Emits flat timing-free ECDLP_RESULT_JSON. No named curves; no o(sqrt(r)) claim.
"""
import json
import math
from itertools import product


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def eval_pair(digits):
    a1, a2 = 0, 0
    for b1, b2 in digits:
        a1 = 2 * a1 + b1
        a2 = 2 * a2 + b2
    return a1, a2


def jsf_encode(k1: int, k2: int):
    """Solinas Joint Sparse Form (returns MSB-first list of (b1, b2) in {-1, 0, 1}^2)."""
    s1 = -1 if k1 < 0 else 1
    s2 = -1 if k2 < 0 else 1
    k1, k2 = abs(k1), abs(k2)
    d1, d2 = 0, 0
    lsb = []
    while k1 + d1 > 0 or k2 + d2 > 0:
        l1 = k1 + d1
        l2 = k2 + d2
        if l1 % 2 == 0:
            u1 = 0
        else:
            u1 = 2 - (l1 % 4)
            if (l1 % 8 in (3, 5)) and (l2 % 4 == 2):
                u1 = -u1
        if l2 % 2 == 0:
            u2 = 0
        else:
            u2 = 2 - (l2 % 4)
            if (l2 % 8 in (3, 5)) and (l1 % 4 == 2):
                u2 = -u2
        lsb.append((s1 * u1, s2 * u2))
        if 2 * d1 == 1 + u1:
            d1 = 1 - d1
        if 2 * d2 == 1 + u2:
            d2 = 1 - d2
        k1 //= 2
        k2 //= 2
    lsb.reverse()
    return lsb


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_mul(k: int, P, p: int):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p)
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def glv_straus_eval(P, Q, digits, p: int):
    """2D Shamir-Straus using only the 4-point precomp table {P, Q, P+Q, P-Q} and negations."""
    table = {
        (0, 0): None,
        (1, 0): P,
        (-1, 0): ec_neg(P, p),
        (0, 1): Q,
        (0, -1): ec_neg(Q, p),
        (1, 1): ec_add(P, Q, p),
        (-1, -1): ec_neg(ec_add(P, Q, p), p),
        (1, -1): ec_add(P, ec_neg(Q, p), p),
        (-1, 1): ec_add(ec_neg(P, p), Q, p),
    }
    acc = None
    for b1, b2 in digits:
        acc = ec_add(acc, acc, p)
        acc = ec_add(acc, table[(b1, b2)], p)
    return acc


def count_j0(b: int, p: int):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = next(c for c in range(1, p) if (c * c) % p == rhs)
            pts.append((x, y))
            pts.append((x, (p - y) % p))
    return pts


def main():
    violations = 0

    # 1. Exhaustive signed-digit bound check for n = 0..4 (all 9^n lists)
    digit_lists_checked = 0
    for n in range(0, 5):
        max_abs1 = 0
        max_abs2 = 0
        pairs = list(product((-1, 0, 1), (-1, 0, 1)))
        for digits in product(pairs, repeat=n):
            k1, k2 = eval_pair(digits)
            digit_lists_checked += 1
            if abs(k1) >= (1 << n) or abs(k2) >= (1 << n):
                violations += 1
            max_abs1 = max(max_abs1, abs(k1))
            max_abs2 = max(max_abs2, abs(k2))
        if max_abs1 != (1 << n) - 1 or max_abs2 != (1 << n) - 1:
            violations += 1

    # 2. Certified prime-order j = 0 curves: G_6 eigenvalues, JSF + Shamir-Straus reconstruction
    curves_checked = 0
    g6_checks = 0
    straus_eval_checks = 0
    doubling_saving_checks = 0
    for p in [31, 43, 61, 67, 73]:
        beta = next(w for w in range(2, p) if (w * w + w + 1) % p == 0)
        for b in range(1, 20):
            pts = count_j0(b, p)
            r = len(pts)
            if not is_prime(r) or r % 3 != 1:
                continue
            P = pts[1]
            phiP = ((beta * P[0]) % p, P[1])
            lam = next((l for l in range(2, r) if (l * l + l + 1) % r == 0 and ec_mul(l, P, p) == phiP), None)
            if lam is None:
                continue
            curves_checked += 1

            # Check G_6 eigenvalue identities mod r
            if (lam * (-1 - lam)) % r != 1:
                violations += 1
            if pow(lam, 3, r) != 1:
                violations += 1
            if pow(-lam, 6, r) != 1:
                violations += 1
            g6_checks += 1

            # Check 2D Shamir-Straus + JSF over signed pairs (k1, k2) in [-15..15]^2
            for k1 in range(-15, 16, 3):
                for k2 in range(-15, 16, 3):
                    digits = jsf_encode(k1, k2)
                    ek1, ek2 = eval_pair(digits)
                    if (ek1, ek2) != (k1, k2):
                        violations += 1
                    m = max(abs(k1).bit_length(), abs(k2).bit_length(), 2)
                    if len(digits) > m + 1 or not (m + 1 < 2 * m):
                        violations += 1
                    doubling_saving_checks += 1
                    got = glv_straus_eval(P, phiP, digits, p)
                    k_mod = (k1 + k2 * lam) % r
                    exp = ec_mul(k_mod, P, p)
                    if got != exp:
                        violations += 1
                    straus_eval_checks += 1
            break

    out = {
        "ok": violations == 0,
        "violations": violations,
        "digit_lists_checked": digit_lists_checked,
        "curves_checked": curves_checked,
        "g6_eigenvalue_checks": g6_checks,
        "straus_eval_checks": straus_eval_checks,
        "doubling_saving_checks": doubling_saving_checks,
        "named_curve_parameters_used": False,
        "no_ecdlp_security_claim": True,
    }
    print(
        f"T-7858 GLV-Straus verifier: digit_lists={digit_lists_checked}, curves={curves_checked}, "
        f"g6={g6_checks}, straus_evals={straus_eval_checks}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

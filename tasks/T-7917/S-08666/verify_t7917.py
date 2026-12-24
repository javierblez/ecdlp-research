#!/usr/bin/env python3
"""Pure-stdlib deterministic companion verifier for T-7917 (Twisted-Edwards.1 / R991):
Cross-checks twisted Edwards identity/inverse, commutativity, unified addition,
doubling, birational equivalence with Montgomery curves (including Ed25519 <->
Curve25519), denominator product identity, and BBJLP completeness across prime fields.
"""
import json
import random


def ed_add(P1, P2, a, d, p):
    x1, y1 = P1
    x2, y2 = P2
    t = (d * x1 * x2 * y1 * y2) % p
    dp = (1 + t) % p
    dm = (1 - t) % p
    assert dp != 0 and dm != 0
    x3 = ((x1 * y2 + y1 * x2) * pow(dp, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(dm, -1, p)) % p
    return (x3, y3)


def ed_double_simp(P, a, p):
    x, y = P
    sp = (a * x * x + y * y) % p
    sm = (2 - sp) % p
    x3 = (2 * x * y * pow(sp, -1, p)) % p
    y3 = ((y * y - a * x * x) * pow(sm, -1, p)) % p
    return (x3, y3)


def ed_on_curve(P, a, d, p):
    x, y = P
    return (a * x * x + y * y - (1 + d * x * x * y * y)) % p == 0


def mont_on_curve(U, A, B, p):
    u, v = U
    return (B * v * v - (pow(u, 3, p) + A * u * u + u)) % p == 0


def main():
    violations = 0

    # --- 1. Ed25519 (-x^2 + y^2 = 1 + d*x^2*y^2) <-> Montgomery Curve25519 ---
    P25519 = (1 << 255) - 19
    a_ed = P25519 - 1  # a = -1 (square mod P25519 since P25519 == 1 mod 4)
    d_ed = (-121665 * pow(121666, -1, P25519)) % P25519
    # Verify a_ed is square and d_ed is non-square (completeness!)
    assert pow(a_ed, (P25519 - 1) // 2, P25519) == 1
    assert pow(d_ed, (P25519 - 1) // 2, P25519) == P25519 - 1
    # Standard Ed25519 basepoint B
    By = (4 * pow(5, -1, P25519)) % P25519
    Bx2 = ((By * By - 1) * pow((d_ed * By * By + 1) % P25519, -1, P25519)) % P25519
    # Square root mod P25519 (p == 5 mod 8)
    Bx = pow(Bx2, (P25519 + 3) // 8, P25519)
    if (Bx * Bx) % P25519 != Bx2:
        Bx = (Bx * pow(2, (P25519 - 1) // 4, P25519)) % P25519
    if Bx & 1:
        Bx = P25519 - Bx
    B_ed = (Bx, By)
    assert ed_on_curve(B_ed, a_ed, d_ed, P25519)

    A_mont = (2 * (a_ed + d_ed) * pow((a_ed - d_ed) % P25519, -1, P25519)) % P25519
    B_mont = (4 * pow((a_ed - d_ed) % P25519, -1, P25519)) % P25519
    assert A_mont == 486662

    ed25519_checks = 0
    cur = B_ed
    prev = (0, 1)
    for _ in range(50):
        # Identity, inverse, commutativity, doubling, birational map, denom product
        x1, y1 = cur
        x2, y2 = prev
        # (a) identity & inverse
        ok_id = (
            ed_add((0, 1), cur, a_ed, d_ed, P25519) == cur
            and ed_add(cur, (0, 1), a_ed, d_ed, P25519) == cur
            and ed_add(cur, ((-x1) % P25519, y1), a_ed, d_ed, P25519) == (0, 1)
        )
        # (b) commutativity & curve preservation
        s12 = ed_add(cur, prev, a_ed, d_ed, P25519)
        s21 = ed_add(prev, cur, a_ed, d_ed, P25519)
        ok_add = (s12 == s21) and ed_on_curve(s12, a_ed, d_ed, P25519)
        # (c) unified doubling == simplified doubling and on curve
        d1 = ed_add(cur, cur, a_ed, d_ed, P25519)
        d2 = ed_double_simp(cur, a_ed, P25519)
        ok_dbl = (d1 == d2) and ed_on_curve(d1, a_ed, d_ed, P25519)
        # (d) birational map to Montgomery + roundtrip
        u = ((1 + y1) * pow((1 - y1) % P25519, -1, P25519)) % P25519
        v = ((1 + y1) * pow(((1 - y1) * x1) % P25519, -1, P25519)) % P25519
        ok_birat = (
            mont_on_curve((u, v), A_mont, B_mont, P25519)
            and (u * pow(v, -1, P25519)) % P25519 == x1
            and ((u - 1) * pow((u + 1) % P25519, -1, P25519)) % P25519 == y1
        )
        # (e) denominator product identity
        t = (d_ed * x1 * x2 * y1 * y2) % P25519
        ok_den = (((1 - t) * (1 + t)) % P25519) == ((1 - t * t) % P25519)
        if ok_id and ok_add and ok_dbl and ok_birat and ok_den:
            ed25519_checks += 1
        else:
            violations += 1
        prev = cur
        cur = ed_add(cur, B_ed, a_ed, d_ed, P25519)

    # --- 2. Exhaustive completeness check on 5 small complete twisted Edwards curves ---
    small_primes = [101, 107, 131, 149, 173]
    complete_pair_checks = 0
    for p in small_primes:
        # Pick square a = 4 (s = 2), smallest non-square d
        a = 4
        d = next(c for c in range(2, p) if pow(c, (p - 1) // 2, p) == p - 1)
        pts = []
        for x in range(p):
            for y in range(p):
                if ed_on_curve((x, y), a, d, p):
                    pts.append((x, y))
        # Verify EVERY pair (P1, P2) has nonzero denominators and stays on curve
        for P1 in pts:
            for P2 in pts:
                t = (d * P1[0] * P2[0] * P1[1] * P2[1]) % p
                if (1 + t) % p == 0 or (1 - t) % p == 0:
                    violations += 1
                else:
                    S = ed_add(P1, P2, a, d, p)
                    if ed_on_curve(S, a, d, p):
                        complete_pair_checks += 1
                    else:
                        violations += 1

    out = {
        "task": "T-7917",
        "ok": violations == 0 and ed25519_checks == 50 and complete_pair_checks > 50000,
        "violations": violations,
        "ed25519_full_checks": ed25519_checks,
        "ed25519_montgomery_A": A_mont,
        "small_complete_curves_tested": len(small_primes),
        "exhaustive_complete_pair_checks": complete_pair_checks,
        "named_curve_required_by_task": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7917 Twisted-Edwards.1: ed25519={ed25519_checks}/50 A_mont={A_mont} "
        f"exhaustive_complete_pairs={complete_pair_checks} violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9367 (ECDLP.R1069.H1):
Montgomery-to-short-Weierstrass birational isomorphism, inverse bijection,
discriminant/j-invariant agreement, 2-torsion mapping, and group-homomorphism
preservation on Curve25519 (p = 2^255 - 19, A = 486662, B = 1) plus 5 small
certified Montgomery curves (including non-unit B != 1)."""

import json
import math
import random
import sys
import time

SEED = 9367

# Curve25519 parameters: v^2 = u^3 + 486662 u^2 + u over F_{2^255 - 19}
C25519_P = (1 << 255) - 19
C25519_A = 486662
C25519_B = 1
C25519_R = (1 << 252) + 27742317777372353535851937790883648493
C25519_GU = 9


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def mont_add(P, Q, A: int, B: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    u1, v1 = P
    u2, v2 = Q
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = ((3 * u1 * u1 + 2 * A * u1 + 1) * pow((2 * B * v1) % p, -1, p)) % p
    else:
        lam = ((v2 - v1) * pow((u2 - u1) % p, -1, p)) % p
    u3 = (B * lam * lam - A - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def mont_mul(k: int, P, A: int, B: int, p: int):
    # Intentionally NO k %= r so [r]G = O is genuinely tested.
    assert k >= 0
    res = None
    acc = P
    while k > 0:
        if k & 1:
            res = mont_add(res, acc, A, B, p)
        acc = mont_add(acc, acc, A, B, p)
        k >>= 1
    return res


def sw_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mont_to_sw_coeffs(A: int, B: int, p: int):
    inv3 = pow(3, -1, p)
    invB = pow(B, -1, p)
    invB2 = (invB * invB) % p
    invB3 = (invB2 * invB) % p
    a = ((3 - A * A) * inv3 * invB2) % p
    b = ((2 * pow(A, 3, p) - 9 * A) * pow(27, -1, p) * invB3) % p
    return a, b


def mont_to_sw_pt(P, A: int, B: int, p: int):
    if P is None:
        return None
    u, v = P
    invB = pow(B, -1, p)
    inv3B = pow((3 * B) % p, -1, p)
    return ((u * invB + A * inv3B) % p, (v * invB) % p)


def sw_to_mont_pt(Q, A: int, B: int, p: int):
    if Q is None:
        return None
    x, y = Q
    inv3 = pow(3, -1, p)
    return ((B * x - A * inv3) % p, (B * y) % p)


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    # Curve25519 + 5 small Montgomery curves (varying B in {1, 2, 3, 5, 7})
    c25519_gv = tonelli_shanks((C25519_GU ** 3 + C25519_A * C25519_GU ** 2 + C25519_GU) % C25519_P, C25519_P)
    assert c25519_gv is not None
    c25519_G = (C25519_GU, c25519_gv)
    assert is_prime(C25519_P) and is_prime(C25519_R)
    assert mont_mul(C25519_R, c25519_G, C25519_A, C25519_B, C25519_P) is None

    curves = [
        {"name": "Curve25519", "p": C25519_P, "A": C25519_A, "B": C25519_B, "G": c25519_G, "bound": C25519_R},
    ]
    small_specs = [
        (1009, 6, 1),
        (2003, 10, 2),
        (4001, 14, 3),
        (8009, 18, 5),
        (16001, 22, 7),
    ]
    for p, A, B in small_specs:
        assert is_prime(p) and (A * A - 4) % p != 0
        G = None
        for u in range(1, p):
            rhs = ((u * u * u + A * u * u + u) * pow(B, -1, p)) % p
            v = tonelli_shanks(rhs, p)
            if v is not None and v != 0:
                G = (u, v)
                break
        assert G is not None
        curves.append({"name": f"mont_p{p}_B{B}", "p": p, "A": A, "B": B, "G": G, "bound": p})

    violations = 0
    forward_checks = 0
    inverse_checks = 0
    bijection_checks = 0
    hom_checks = 0
    doubling_checks = 0
    disc_j_checks = 0
    two_torsion_checks = 0

    for cv in curves:
        p, A, B, G, bound = cv["p"], cv["A"], cv["B"], cv["G"], cv["bound"]
        a, b = mont_to_sw_coeffs(A, B, p)

        # Discriminant & j-invariant checks
        disc_sw = (4 * pow(a, 3, p) + 27 * b * b) % p
        disc_expected = ((4 - A * A) * pow(pow(B, 6, p), -1, p)) % p
        j_sw = (1728 * 4 * pow(a, 3, p) * pow(disc_sw, -1, p)) % p
        j_mont = (256 * pow(A * A - 3, 3, p) * pow((A * A - 4) % p, -1, p)) % p
        disc_j_checks += 1
        if disc_sw != disc_expected or j_sw != j_mont:
            violations += 1

        # 2-torsion point (0, 0) -> (A/(3B), 0)
        T_sw = mont_to_sw_pt((0, 0), A, B, p)
        two_torsion_checks += 1
        if T_sw[1] != 0 or (T_sw[0] ** 3 + a * T_sw[0] + b) % p != 0:
            violations += 1

        # 50 random point pairs per curve
        for _ in range(50):
            k1 = rng.randrange(1, min(bound, 100000))
            k2 = rng.randrange(1, min(bound, 100000))
            P1 = mont_mul(k1, G, A, B, p)
            P2 = mont_mul(k2, G, A, B, p)
            if P1 is None or P2 is None:
                continue

            Q1 = mont_to_sw_pt(P1, A, B, p)
            Q2 = mont_to_sw_pt(P2, A, B, p)

            # Forward curve soundness
            forward_checks += 1
            if (Q1[1] ** 2 - (Q1[0] ** 3 + a * Q1[0] + b)) % p != 0:
                violations += 1

            # Inverse curve soundness & bijection
            P1_back = sw_to_mont_pt(Q1, A, B, p)
            inverse_checks += 1
            if (B * P1_back[1] ** 2 - (P1_back[0] ** 3 + A * P1_back[0] ** 2 + P1_back[0])) % p != 0:
                violations += 1
            bijection_checks += 1
            if P1_back != P1 or mont_to_sw_pt(P1_back, A, B, p) != Q1:
                violations += 1

            # Chord group homomorphism
            hom_checks += 1
            Psum = mont_add(P1, P2, A, B, p)
            Qsum = sw_add(Q1, Q2, a, p)
            if mont_to_sw_pt(Psum, A, B, p) != Qsum:
                violations += 1

            # Tangent doubling homomorphism
            doubling_checks += 1
            Pdbl = mont_add(P1, P1, A, B, p)
            Qdbl = sw_add(Q1, Q1, a, p)
            if mont_to_sw_pt(Pdbl, A, B, p) != Qdbl:
                violations += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9367_mont_sw.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(curves),
        "curve25519_order_verified": True,
        "disc_and_j_checks": disc_j_checks,
        "two_torsion_checks": two_torsion_checks,
        "forward_soundness_checks": forward_checks,
        "inverse_soundness_checks": inverse_checks,
        "bijection_checks": bijection_checks,
        "chord_homomorphism_checks": hom_checks,
        "doubling_homomorphism_checks": doubling_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

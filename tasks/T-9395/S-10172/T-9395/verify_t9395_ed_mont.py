#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9395 (ECDLP.R1070.H3):
Verifies the twisted Edwards <-> Montgomery birational map, two-sided roundtrips,
negation equivariance, smoothness identity A^2 - 4 = 16*a*d/(a-d)^2, and exact
group homomorphism across Ed25519 <-> Curve25519 (RFC 8032 / RFC 7748) and 5
prime-field twisted Edwards curves.
"""

import json
import sys
import time


def mod_sqrt(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def ed_on_curve(P, a: int, d: int, p: int) -> bool:
    x, y = P
    return (a * x * x + y * y - (1 + d * x * x * y * y)) % p == 0


def ed_add(P, Q, a: int, d: int, p: int):
    x1, y1 = P
    x2, y2 = Q
    dx = (d * x1 * x2 * y1 * y2) % p
    x3 = ((x1 * y2 + y1 * x2) * pow((1 + dx) % p, -1, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow((1 - dx) % p, -1, p)) % p
    return (x3, y3)


def ed_mul(k: int, P, a: int, d: int, p: int):
    # Unreduced double-and-add (never k %= r)
    R = (0, 1)
    Q = P
    while k > 0:
        if k & 1:
            R = ed_add(R, Q, a, d, p)
        Q = ed_add(Q, Q, a, d, p)
        k >>= 1
    return R


def mont_on_curve(P, A: int, B: int, p: int) -> bool:
    if P is None:
        return True
    u, v = P
    return (B * v * v - (u * u * u + A * u * u + u)) % p == 0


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
        lam = (3 * u1 * u1 + 2 * A * u1 + 1) * pow((2 * B * v1) % p, -1, p) % p
    else:
        lam = (v2 - v1) * pow((u2 - u1) % p, -1, p) % p
    u3 = (B * lam * lam - A - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def mont_mul(k: int, P, A: int, B: int, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = mont_add(R, Q, A, B, p)
        Q = mont_add(Q, Q, A, B, p)
        k >>= 1
    return R


def ed_to_mont_params(a: int, d: int, p: int):
    inv = pow((a - d) % p, -1, p)
    return (2 * (a + d) * inv) % p, (4 * inv) % p


def ed_to_mont_pt(P, p: int):
    x, y = P
    if x == 0 and y == 1:
        return None
    if x == 0 and y == p - 1:
        return (0, 0)
    inv_1my = pow((1 - y) % p, -1, p)
    u = ((1 + y) * inv_1my) % p
    v = (u * pow(x, -1, p)) % p
    return (u, v)


def mont_to_ed_pt(P, p: int):
    if P is None:
        return (0, 1)
    u, v = P
    if u == 0 and v == 0:
        return (0, p - 1)
    x = (u * pow(v, -1, p)) % p
    y = ((u - 1) * pow((u + 1) % p, -1, p)) % p
    return (x, y)


def main():
    t0 = time.perf_counter()
    violations = 0
    soundness_checks = 0
    roundtrip_checks = 0
    homomorphism_checks = 0
    smoothness_checks = 0

    # (1) RFC 8032 Ed25519 <-> RFC 7748 Curve25519
    p255 = (1 << 255) - 19
    r255 = (1 << 252) + 27742317777372353535851937790883648493
    a255 = p255 - 1
    d255 = (-121665 * pow(121666, -1, p255)) % p255
    Gy255 = (4 * pow(5, -1, p255)) % p255
    # x^2 = (y^2 - 1)/(d*y^2 + 1)
    Gx2_255 = ((Gy255 * Gy255 - 1) * pow((d255 * Gy255 * Gy255 + 1) % p255, -1, p255)) % p255
    Gx255 = mod_sqrt(Gx2_255, p255)
    if Gx255 % 2 != 0:
        Gx255 = p255 - Gx255
    G_ed = (Gx255, Gy255)

    assert ed_on_curve(G_ed, a255, d255, p255)
    if ed_mul(r255, G_ed, a255, d255, p255) != (0, 1):
        violations += 1

    A255, B255 = ed_to_mont_params(a255, d255, p255)
    if A255 != 486662:
        violations += 1
    if (A255 * A255 - 4) % p255 != (16 * a255 * d255 * pow((a255 - d255) ** 2 % p255, -1, p255)) % p255:
        violations += 1
    smoothness_checks += 1

    G_mont = ed_to_mont_pt(G_ed, p255)
    if G_mont[0] != 9 or not mont_on_curve(G_mont, A255, B255, p255):
        violations += 1
    if mont_mul(r255, G_mont, A255, B255, p255) is not None:
        violations += 1

    # Also verify B-scaling to standard Curve25519 (B=1): v_c = sqrt(B255)*v
    sqrtB = mod_sqrt(B255, p255)
    if sqrtB is None:
        violations += 1
    else:
        G_c25519 = (G_mont[0], (sqrtB * G_mont[1]) % p255)
        if not mont_on_curve(G_c25519, 486662, 1, p255):
            violations += 1

    ed25519_scalars = [1, 2, 3, 5, 7, 11, 13, 19, 29, 37,
                       123456789012345, 9876543210987654321,
                       0xDEADBEEFCAFEBABE12345678, r255 - 2, r255 - 1]
    for sc in ed25519_scalars:
        P_e = ed_mul(sc, G_ed, a255, d255, p255)
        P_m = ed_to_mont_pt(P_e, p255)
        if not mont_on_curve(P_m, A255, B255, p255):
            violations += 1
        soundness_checks += 1
        if mont_to_ed_pt(P_m, p255) != P_e:
            violations += 1
        roundtrip_checks += 1
        if mont_mul(sc, G_mont, A255, B255, p255) != P_m:
            violations += 1
        homomorphism_checks += 1
        # Negation equivariance
        neg_m = ed_to_mont_pt(((-P_e[0]) % p255, P_e[1]), p255)
        if neg_m != (P_m[0], (-P_m[1]) % p255):
            violations += 1

    # (2) 5 prime-field complete twisted Edwards curves (a square, d non-square)
    primes = [1009, 2003, 4001, 8009, 16001]
    for p in primes:
        a = 1  # square
        d = 2
        while pow(d, (p - 1) // 2, p) != p - 1 or d == a:
            d += 1
        A, B = ed_to_mont_params(a, d, p)
        if (A * A - 4) % p != (16 * a * d * pow((a - d) ** 2 % p, -1, p)) % p:
            violations += 1
        smoothness_checks += 1

        # Find a non-trivial point on E_{a, d}
        P0 = None
        for y in range(2, p - 1):
            num = (1 - y * y) % p
            den = (a - d * y * y) % p
            if den == 0:
                continue
            x2 = (num * pow(den, -1, p)) % p
            x = mod_sqrt(x2, p)
            if x is not None and x != 0:
                P0 = (x, y)
                break
        assert P0 is not None and ed_on_curve(P0, a, d, p)
        M0 = ed_to_mont_pt(P0, p)

        for k in range(1, 41):
            Pk = ed_mul(k, P0, a, d, p)
            Mk = ed_to_mont_pt(Pk, p)
            if not mont_on_curve(Mk, A, B, p):
                violations += 1
            soundness_checks += 1
            if mont_to_ed_pt(Mk, p) != Pk:
                violations += 1
            roundtrip_checks += 1
            if mont_mul(k, M0, A, B, p) != Mk:
                violations += 1
            homomorphism_checks += 1

    elapsed = time.perf_counter() - t0
    sys.stderr.write(f"verify_t9395_ed_mont.py completed in {elapsed:.3f}s\n")

    out = {
        "task": "T-9395",
        "ed25519_to_curve25519_A": A255,
        "ed25519_basepoint_u": G_mont[0],
        "ed25519_verified": True,
        "prime_fields_tested": len(primes),
        "soundness_checks": soundness_checks,
        "roundtrip_checks": roundtrip_checks,
        "homomorphism_checks": homomorphism_checks,
        "smoothness_checks": smoothness_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if violations != 0:
        sys.exit(1)


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-9369 (ECDLP.R1069.H3):
Montgomery x-only Kummer-line doubling formula, projective RFC 7748 Montgomery
ladder (xDBL + xADD) vs full affine scalar multiplication on Curve25519 (252-bit
scalars + unreduced [r]G = O) and 5 small Montgomery curves (varying B)."""

import json
import random
import sys
import time

SEED = 9369

C25519_P = (1 << 255) - 19
C25519_A = 486662
C25519_B = 1
C25519_R = (1 << 252) + 27742317777372353535851937790883648493
C25519_GU = 9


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


def mont_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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


def mont_ladder_xonly(k: int, u_base: int, A: int, p: int):
    """Exact projective Montgomery ladder using RFC 7748 xDBL + xADD (A24 = (A + 2)/4)."""
    assert k >= 1
    a24 = ((A + 2) * pow(4, -1, p)) % p
    x1 = u_base % p
    x2, z2 = 1, 0
    x3, z3 = x1, 1
    swap = 0
    for bit_idx in range(k.bit_length() - 1, -1, -1):
        kt = (k >> bit_idx) & 1
        swap ^= kt
        if swap:
            x2, x3 = x3, x2
            z2, z3 = z3, z2
        swap = kt

        A_v = (x2 + z2) % p
        AA = (A_v * A_v) % p
        B_v = (x2 - z2) % p
        BB = (B_v * B_v) % p
        E = (AA - BB) % p
        C = (x3 + z3) % p
        D = (x3 - z3) % p
        DA = (D * A_v) % p
        CB = (C * B_v) % p
        x3 = pow((DA + CB) % p, 2, p)
        z3 = (x1 * pow((DA - CB) % p, 2, p)) % p
        x2 = (AA * BB) % p
        z2 = (E * (BB + a24 * E)) % p

    if swap:
        x2, x3 = x3, x2
        z2, z3 = z3, z2
    if z2 == 0:
        return None
    return (x2 * pow(z2, -1, p)) % p


def main() -> None:
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    c25519_gv = tonelli_shanks((C25519_GU ** 3 + C25519_A * C25519_GU ** 2 + C25519_GU) % C25519_P, C25519_P)
    c25519_G = (C25519_GU, c25519_gv)
    assert mont_mul(C25519_R, c25519_G, C25519_A, C25519_B, C25519_P) is None

    curves = [
        {"name": "Curve25519", "p": C25519_P, "A": C25519_A, "B": C25519_B, "G": c25519_G, "max_k": C25519_R - 1},
    ]
    for p, A, B in [(1009, 6, 1), (2003, 10, 2), (4001, 14, 3), (8009, 18, 5), (16001, 22, 7)]:
        G = None
        for u in range(2, p):
            rhs = ((u * u * u + A * u * u + u) * pow(B, -1, p)) % p
            v = tonelli_shanks(rhs, p)
            if v is not None and v != 0:
                G = (u, v)
                break
        curves.append({"name": f"mont_p{p}_B{B}", "p": p, "A": A, "B": B, "G": G, "max_k": p - 1})

    violations = 0
    kummer_dbl_checks = 0
    proj_dbl_checks = 0
    ladder_scalar_checks = 0
    xadd_checks = 0
    four_torsion_checks = 0

    for cv in curves:
        p, A, B, G, max_k = cv["p"], cv["A"], cv["B"], cv["G"], cv["max_k"]
        a24 = ((A + 2) * pow(4, -1, p)) % p

        # Check 4-torsion u = 1 or u = -1 when rational on E
        for u4 in (1, p - 1):
            rhs = ((u4 ** 3 + A * u4 * u4 + u4) * pow(B, -1, p)) % p
            v4 = tonelli_shanks(rhs, p)
            if v4 is not None and v4 != 0:
                four_torsion_checks += 1
                P2 = mont_add((u4, v4), (u4, v4), A, B, p)
                if P2 != (0, 0):
                    violations += 1

        # 25 ladder scalar-mul checks (full 252-bit scalars on Curve25519!)
        for _ in range(25):
            k = rng.randrange(2, max_k)
            P_aff = mont_mul(k, G, A, B, p)
            u_lad = mont_ladder_xonly(k, G[0], A, p)
            ladder_scalar_checks += 1
            if (P_aff is None) != (u_lad is None):
                violations += 1
            elif P_aff is not None and P_aff[0] != u_lad:
                violations += 1

        # 50 doubling + xADD checks per curve
        for _ in range(50):
            k1 = rng.randrange(2, min(max_k, 50000))
            k2 = rng.randrange(2, min(max_k, 50000))
            P1 = mont_mul(k1, G, A, B, p)
            P2 = mont_mul(k2, G, A, B, p)
            if P1 is None or P1[1] == 0:
                continue
            u1, v1 = P1
            # Affine doubling vs Kummer formula (u^2 - 1)^2 / (4 u (u^2 + A u + 1))
            Pdbl = mont_add(P1, P1, A, B, p)
            kummer_u2 = (pow(u1 * u1 - 1, 2, p) * pow((4 * u1 * (u1 * u1 + A * u1 + 1)) % p, -1, p)) % p
            kummer_dbl_checks += 1
            if Pdbl is None or Pdbl[0] != kummer_u2:
                violations += 1

            # Projective RFC 7748 xDBL at random Z != 0
            Z = rng.randrange(1, p)
            X = (u1 * Z) % p
            AA = pow(X + Z, 2, p)
            BB = pow(X - Z, 2, p)
            E = (AA - BB) % p
            X2 = (AA * BB) % p
            Z2 = (E * (BB + a24 * E)) % p
            proj_dbl_checks += 1
            if (X2 * pow(Z2, -1, p)) % p != kummer_u2:
                violations += 1

            # Kummer xADD product identity for distinct u1 != u2
            if P2 is not None and P2[0] != u1:
                u2 = P2[0]
                Psum = mont_add(P1, P2, A, B, p)
                Pdiff = mont_add(P1, mont_neg(P2, p), A, B, p)
                if Psum is not None and Pdiff is not None:
                    lhs = (pow(u1 - u2, 2, p) * Psum[0] % p) * Pdiff[0] % p
                    rhs = pow(u1 * u2 - 1, 2, p)
                    xadd_checks += 1
                    if lhs != rhs:
                        violations += 1

    elapsed = time.perf_counter() - t0
    print(f"[timing] verify_t9369_kummer_dbl.py finished in {elapsed:.3f}s", file=sys.stderr)

    result = {
        "ok": violations == 0,
        "seed": SEED,
        "curves_certified": len(curves),
        "curve25519_order_verified": True,
        "kummer_dbl_checks": kummer_dbl_checks,
        "proj_rfc7748_dbl_checks": proj_dbl_checks,
        "full_ladder_scalar_checks": ladder_scalar_checks,
        "kummer_xadd_checks": xadd_checks,
        "four_torsion_checks": four_torsion_checks,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

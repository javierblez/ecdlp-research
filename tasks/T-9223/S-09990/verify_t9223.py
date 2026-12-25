#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9223 (ECDLP.R398.H1):
General short-Weierstrass [2]P division-polynomial curve preservation and 3-torsion
identity on NIST P-256 (secp256r1).

Verifies:
  1. Exact Z checks (50 random tuples) of both polynomial identities of ECDLP.R398.H1:
       phi2^3 + a*phi2*(4*f)^2 + b*(4*f)^3 == omega2^2,
       phi2 - 4*x*f == -psi3.
  2. NIST P-256 curve certification: p, n prime (25-base MR), G on curve, unreduced
     [n]G = O and [n - 1]G = -G (NO k %= n reduction).
  3. Across 50 deterministic points P_i = [k_i]G on NIST P-256 (SEED = 9223):
       - Exact affine doubling [2]P_i == (phi2(x)/(4*f(x)), omega2(x)/(8*y^3));
       - Both polynomial identities mod p;
       - 3-torsion relation x([2]P_i) - x(P_i) == -psi3(x)/(4*f(x)) mod p.
"""

import json
import random
import sys
import time


SEED = 9223
N_POINTS = 50
N_Z_CHECKS = 50

# NIST P-256 (FIPS 186-4 / SEC 2 secp256r1)
P256_P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
P256_A = P256_P - 3
P256_B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
P256_N = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
P256_G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
    for p in bases:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in bases:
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


def eval_divpolys(a: int, b: int, x: int):
    f = x**3 + a * x + b
    phi2 = x**4 - 2 * a * x**2 - 8 * b * x + a**2
    omega2 = (
        x**6 + 5 * a * x**4 + 20 * b * x**3
        - 5 * a**2 * x**2 - 4 * a * b * x - a**3 - 8 * b**2
    )
    psi3 = 3 * x**4 + 6 * a * x**2 + 12 * b * x - a**2
    return f, phi2, omega2, psi3


def eval_divpolys_mod(a: int, b: int, x: int, p: int):
    x2 = (x * x) % p
    x3 = (x2 * x) % p
    x4 = (x2 * x2) % p
    x6 = (x4 * x2) % p
    a2 = (a * a) % p
    a3 = (a2 * a) % p
    b2 = (b * b) % p
    f = (x3 + a * x + b) % p
    phi2 = (x4 - 2 * a * x2 - 8 * b * x + a2) % p
    omega2 = (x6 + 5 * a * x4 + 20 * b * x3 - 5 * a2 * x2 - 4 * a * b * x - a3 - 8 * b2) % p
    psi3 = (3 * x4 + 6 * a * x2 + 12 * b * x - a2) % p
    return f, phi2, omega2, psi3


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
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


def ec_mul_unreduced(k: int, P, a: int, p: int):
    """Exact unreduced double-and-add scalar multiplication (never reduces k mod n)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), a, p)
    res = None
    cur = P
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        n >>= 1
    return res


def main():
    t0 = time.perf_counter()
    violations = 0
    rng = random.Random(SEED)

    # 1. Exact integer checks of both ECDLP.R398.H1 identities
    z_curve_ok = 0
    z_torsion_ok = 0
    for _ in range(N_Z_CHECKS):
        a = rng.randint(-20, 20)
        b = rng.randint(-20, 20)
        x = rng.randint(-20, 20)
        f, ph2, om2, ps3 = eval_divpolys(a, b, x)
        if ph2**3 + a * ph2 * (4 * f) ** 2 + b * (4 * f) ** 3 == om2**2:
            z_curve_ok += 1
        else:
            violations += 1
        if ph2 - 4 * x * f == -ps3:
            z_torsion_ok += 1
        else:
            violations += 1

    # 2. NIST P-256 certification
    p_prime_ok = is_probable_prime(P256_P)
    n_prime_ok = is_probable_prime(P256_N)
    disc_nonzero = (4 * pow(P256_A, 3, P256_P) + 27 * pow(P256_B, 2, P256_P)) % P256_P != 0
    g_order_ok = (
        ec_on_curve(P256_G, P256_A, P256_B, P256_P)
        and ec_mul_unreduced(P256_N, P256_G, P256_A, P256_P) is None
        and ec_mul_unreduced(P256_N - 1, P256_G, P256_A, P256_P) == ec_neg(P256_G, P256_P)
    )
    if not (p_prime_ok and n_prime_ok and disc_nonzero and g_order_ok):
        violations += 1

    # 3. 50 deterministic points on NIST P-256 (including G itself as point 0)
    scalars = [1]
    seen = {1}
    while len(scalars) < N_POINTS:
        k = rng.randrange(2, P256_N - 1)
        if k not in seen:
            seen.add(k)
            scalars.append(k)

    doubling_match_ok = 0
    mod_curve_id_ok = 0
    mod_torsion_id_ok = 0
    x_diff_psi3_ok = 0

    for k in scalars:
        Pt = ec_mul_unreduced(k, P256_G, P256_A, P256_P)
        assert Pt is not None and ec_on_curve(Pt, P256_A, P256_B, P256_P)
        x, y = Pt
        f, ph2, om2, ps3 = eval_divpolys_mod(P256_A, P256_B, x, P256_P)
        assert (y * y - f) % P256_P == 0

        if (pow(ph2, 3, P256_P) + P256_A * ph2 * pow(4 * f % P256_P, 2, P256_P) + P256_B * pow(4 * f % P256_P, 3, P256_P) - om2 * om2) % P256_P == 0:
            mod_curve_id_ok += 1
        else:
            violations += 1

        if (ph2 - 4 * x * f + ps3) % P256_P == 0:
            mod_torsion_id_ok += 1
        else:
            violations += 1

        # Exact affine [2]P vs (phi2 / (4*f), omega2 / (8*y^3))
        dbl_affine = ec_add(Pt, Pt, P256_A, P256_P)
        x2_div = (ph2 * pow((4 * f) % P256_P, -1, P256_P)) % P256_P
        y2_div = (om2 * pow((8 * pow(y, 3, P256_P)) % P256_P, -1, P256_P)) % P256_P
        dbl_div = (x2_div, y2_div)

        if dbl_affine == dbl_div and ec_on_curve(dbl_div, P256_A, P256_B, P256_P):
            doubling_match_ok += 1
        else:
            violations += 1

        if ((x2_div - x) - (-ps3 * pow((4 * f) % P256_P, -1, P256_P))) % P256_P == 0:
            x_diff_psi3_ok += 1
        else:
            violations += 1

    all_ok = (
        violations == 0
        and p_prime_ok
        and n_prime_ok
        and disc_nonzero
        and g_order_ok
        and z_curve_ok == N_Z_CHECKS
        and z_torsion_ok == N_Z_CHECKS
        and doubling_match_ok == N_POINTS
        and mod_curve_id_ok == N_POINTS
        and mod_torsion_id_ok == N_POINTS
        and x_diff_psi3_ok == N_POINTS
    )
    assert all_ok

    out = {
        "task_id": "T-9223",
        "seed": SEED,
        "curve": "NIST_P256",
        "p256_p": str(P256_P),
        "p256_n": str(P256_N),
        "p_prime_ok": p_prime_ok,
        "n_prime_ok": n_prime_ok,
        "disc_nonzero_ok": disc_nonzero,
        "g_order_n_unreduced_ok": g_order_ok,
        "z_checks": N_Z_CHECKS,
        "z_curve_preservation_ok": z_curve_ok,
        "z_three_torsion_ok": z_torsion_ok,
        "points_checked": N_POINTS,
        "p256_doubling_exact_match_ok": doubling_match_ok,
        "p256_mod_curve_identity_ok": mod_curve_id_ok,
        "p256_mod_three_torsion_ok": mod_torsion_id_ok,
        "p256_x_diff_psi3_ok": x_diff_psi3_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9223.py] NIST P-256: Z_ids={z_curve_ok}/{N_Z_CHECKS}, "
        f"[n]G=O={g_order_ok}, [2]P==divpoly={doubling_match_ok}/{N_POINTS}, "
        f"psi3_diff={x_diff_psi3_ok}/{N_POINTS}, violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

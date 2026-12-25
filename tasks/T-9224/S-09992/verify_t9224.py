#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9224 (ECDLP.R398.H2):
General short-Weierstrass [3]P degree-27 curve preservation and 5-torsion identity.

Verifies:
  1. Exact Z checks (50 random tuples) of both identities of ECDLP.R398.H2:
       phi2 * psi3^2 - 4 * f * phi3 == psi5,
       phi3^3 + a * phi3 * psi3^4 + b * psi3^6 == f * (psi5 - 4 * omega2^2)^2.
  2. NIST P-256 certification (unreduced [n]G = O, [n - 1]G = -G) and exact equality
       [3]P == (phi3 / psi3^2, y * (psi5 - 4 * omega2^2) / psi3^3)
     plus both polynomial identities mod p across 50 deterministic NIST P-256 points (SEED = 9224).
  3. Concrete 5-torsion point over F_{1000003} on the smooth Tate 5-torsion short-Weierstrass
     curve y^2 = x^3 - 27*x + 55350 (a = 999976, b = 55350 mod 1000003):
       P5 = (999982, 999787) satisfies [5]P5 = O, [3]P5 = -[2]P5, and psi5(x(k*P5)) == 0 (mod p)
       for all four nonzero 5-torsion points k in {1, 2, 3, 4}, while psi3 != 0.
"""

import json
import random
import sys
import time


SEED = 9224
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

# Concrete 5-torsion curve over F_{1000003} (short Weierstrass of Tate normal form t = 2)
TORS5_P = 1000003
TORS5_A = (TORS5_P - 27) % TORS5_P
TORS5_B = 55350
TORS5_PT = (TORS5_P - 21, TORS5_P - 216)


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


def eval_polys_z(a: int, b: int, x: int):
    f = x**3 + a * x + b
    phi2 = x**4 - 2 * a * x**2 - 8 * b * x + a**2
    omega2 = (
        x**6 + 5 * a * x**4 + 20 * b * x**3
        - 5 * a**2 * x**2 - 4 * a * b * x - a**3 - 8 * b**2
    )
    psi3 = 3 * x**4 + 6 * a * x**2 + 12 * b * x - a**2
    phi3 = x * psi3**2 - 8 * f * omega2
    psi5 = 32 * f**2 * omega2 - psi3**3
    return f, phi2, omega2, psi3, phi3, psi5


def eval_polys_mod(a: int, b: int, x: int, p: int):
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
    phi3 = (x * psi3 * psi3 - 8 * f * omega2) % p
    psi5 = (32 * f * f * omega2 - pow(psi3, 3, p)) % p
    return f, phi2, omega2, psi3, phi3, psi5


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

    # 1. Exact Z checks of both ECDLP.R398.H2 identities
    z_five_torsion_ok = 0
    z_deg27_curve_ok = 0
    for _ in range(N_Z_CHECKS):
        a = rng.randint(-12, 12)
        b = rng.randint(-12, 12)
        x = rng.randint(-12, 12)
        f, ph2, om2, ps3, ph3, ps5 = eval_polys_z(a, b, x)
        if ph2 * ps3**2 - 4 * f * ph3 == ps5:
            z_five_torsion_ok += 1
        else:
            violations += 1
        if ph3**3 + a * ph3 * ps3**4 + b * ps3**6 == f * (ps5 - 4 * om2**2) ** 2:
            z_deg27_curve_ok += 1
        else:
            violations += 1

    # 2. NIST P-256 certification and 50-point [3]P division-polynomial verification
    p256_prime_ok = is_probable_prime(P256_P) and is_probable_prime(P256_N)
    p256_g_order_ok = (
        ec_on_curve(P256_G, P256_A, P256_B, P256_P)
        and ec_mul_unreduced(P256_N, P256_G, P256_A, P256_P) is None
        and ec_mul_unreduced(P256_N - 1, P256_G, P256_A, P256_P) == ec_neg(P256_G, P256_P)
    )
    if not (p256_prime_ok and p256_g_order_ok):
        violations += 1

    scalars = [1]
    seen = {1}
    while len(scalars) < N_POINTS:
        k = rng.randrange(2, P256_N - 1)
        if k not in seen:
            seen.add(k)
            scalars.append(k)

    p256_triple_match_ok = 0
    p256_five_torsion_id_ok = 0
    p256_deg27_id_ok = 0

    for k in scalars:
        Pt = ec_mul_unreduced(k, P256_G, P256_A, P256_P)
        assert Pt is not None and ec_on_curve(Pt, P256_A, P256_B, P256_P)
        x, y = Pt
        f, ph2, om2, ps3, ph3, ps5 = eval_polys_mod(P256_A, P256_B, x, P256_P)

        if (ph2 * ps3 * ps3 - 4 * f * ph3 - ps5) % P256_P == 0:
            p256_five_torsion_id_ok += 1
        else:
            violations += 1

        lhs_deg27 = (pow(ph3, 3, P256_P) + P256_A * ph3 * pow(ps3, 4, P256_P) + P256_B * pow(ps3, 6, P256_P)) % P256_P
        rhs_deg27 = (f * pow((ps5 - 4 * om2 * om2) % P256_P, 2, P256_P)) % P256_P
        if lhs_deg27 == rhs_deg27:
            p256_deg27_id_ok += 1
        else:
            violations += 1

        # Exact affine [3]P vs (phi3 / psi3^2, y * (psi5 - 4 * omega2^2) / psi3^3)
        pt3_affine = ec_add(ec_add(Pt, Pt, P256_A, P256_P), Pt, P256_A, P256_P)
        inv_ps3 = pow(ps3, -1, P256_P)
        inv_ps3_2 = (inv_ps3 * inv_ps3) % P256_P
        inv_ps3_3 = (inv_ps3_2 * inv_ps3) % P256_P
        x3_div = (ph3 * inv_ps3_2) % P256_P
        y3_div = (y * (ps5 - 4 * om2 * om2) % P256_P * inv_ps3_3) % P256_P
        pt3_div = (x3_div, y3_div)

        if pt3_affine == pt3_div and ec_on_curve(pt3_div, P256_A, P256_B, P256_P):
            p256_triple_match_ok += 1
        else:
            violations += 1

    # 3. Concrete 5-torsion point check over F_{1000003}
    t5_prime_ok = is_probable_prime(TORS5_P)
    t5_smooth_ok = (4 * pow(TORS5_A, 3, TORS5_P) + 27 * pow(TORS5_B, 2, TORS5_P)) % TORS5_P != 0
    t5_on_curve = ec_on_curve(TORS5_PT, TORS5_A, TORS5_B, TORS5_P)
    t5_order5_ok = (
        ec_mul_unreduced(5, TORS5_PT, TORS5_A, TORS5_P) is None
        and ec_mul_unreduced(4, TORS5_PT, TORS5_A, TORS5_P) == ec_neg(TORS5_PT, TORS5_P)
    )
    t5_psi5_zero_count = 0
    t5_triple_eq_neg_double_count = 0
    for mult in (1, 2, 3, 4):
        Q5 = ec_mul_unreduced(mult, TORS5_PT, TORS5_A, TORS5_P)
        assert Q5 is not None and ec_on_curve(Q5, TORS5_A, TORS5_B, TORS5_P)
        f5, ph2_5, om2_5, ps3_5, ph3_5, ps5_5 = eval_polys_mod(TORS5_A, TORS5_B, Q5[0], TORS5_P)
        if ps5_5 == 0 and ps3_5 != 0:
            t5_psi5_zero_count += 1
        else:
            violations += 1
        q3 = ec_mul_unreduced(3, Q5, TORS5_A, TORS5_P)
        q2 = ec_mul_unreduced(2, Q5, TORS5_A, TORS5_P)
        if q3 == ec_neg(q2, TORS5_P) and q3[0] == q2[0]:
            t5_triple_eq_neg_double_count += 1
        else:
            violations += 1

    if not (t5_prime_ok and t5_smooth_ok and t5_on_curve and t5_order5_ok):
        violations += 1

    all_ok = (
        violations == 0
        and p256_prime_ok
        and p256_g_order_ok
        and z_five_torsion_ok == N_Z_CHECKS
        and z_deg27_curve_ok == N_Z_CHECKS
        and p256_triple_match_ok == N_POINTS
        and p256_five_torsion_id_ok == N_POINTS
        and p256_deg27_id_ok == N_POINTS
        and t5_prime_ok
        and t5_smooth_ok
        and t5_on_curve
        and t5_order5_ok
        and t5_psi5_zero_count == 4
        and t5_triple_eq_neg_double_count == 4
    )
    assert all_ok

    out = {
        "task_id": "T-9224",
        "seed": SEED,
        "z_checks": N_Z_CHECKS,
        "z_five_torsion_ok": z_five_torsion_ok,
        "z_deg27_curve_ok": z_deg27_curve_ok,
        "p256_prime_ok": p256_prime_ok,
        "p256_g_order_n_unreduced_ok": p256_g_order_ok,
        "p256_points_checked": N_POINTS,
        "p256_triple_exact_match_ok": p256_triple_match_ok,
        "p256_five_torsion_id_ok": p256_five_torsion_id_ok,
        "p256_deg27_curve_id_ok": p256_deg27_id_ok,
        "tors5_p": TORS5_P,
        "tors5_a": TORS5_A,
        "tors5_b": TORS5_B,
        "tors5_Px": TORS5_PT[0],
        "tors5_Py": TORS5_PT[1],
        "tors5_smooth_and_order5_ok": t5_prime_ok and t5_smooth_ok and t5_on_curve and t5_order5_ok,
        "tors5_psi5_zero_all_4_pts": t5_psi5_zero_count,
        "tors5_3P_eq_neg2P_all_4_pts": t5_triple_eq_neg_double_count,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9224.py] Z_deg27={z_deg27_curve_ok}/{N_Z_CHECKS}, "
        f"P-256 [3]P==divpoly={p256_triple_match_ok}/{N_POINTS}, "
        f"F_1000003 5-torsion psi5=0: {t5_psi5_zero_count}/4, "
        f"violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

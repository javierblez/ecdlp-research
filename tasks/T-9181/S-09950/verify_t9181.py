#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9181 (ECDLP.R417J0.H1):
Barreto-Naehrig D = -3 CM norm identities and quadratic-twist 3-divisibility.

Verifies:
  1. Ethereum BN254 (alt_bn128, u = 4965661367192848881, E: y^2 = x^3 + 3):
     - Exact match of p(u), r(u) to canonical EIP-196 BN254 constants;
     - All four ECDLP.R417J0.H1 polynomial identities plus Eisenstein Frobenius norm identities;
     - 25-base Miller-Rabin primality of p(u) and r(u) (p = 7 mod 12, r = 1 mod 6);
     - Unreduced binary scalar multiplication [r(u)]G = O and [r(u)-1]G = -G for G = (1, 2)
       (NO k %= r reduction);
     - Exact quadratic-twist 3-divisibility 3 | |E_tw(F_p)| = p(u) + 1 + t(u) = 3*q_tw(u),
       explicit F_p-rational 3-torsion point T3 = (0, sqrt(-3)) on E_tw: y^2 = x^3 - 3 with
       [3]T3 = O, and unreduced [|E_tw(F_p)|]Q_tw = O on a live affine point Q_tw in E_tw(F_p).
  2. Five small prime-pair BN curves (|u| <= 12):
     - Exact O(p) Legendre point counts confirming #E(F_p) = r(u) and
       #E_tw(F_p) = p(u) + 1 + t(u) = 3*q_tw(u) with exact 3-torsion witness on E_tw.
"""

import json
import sys
import time


# Canonical EIP-196 BN254 (alt_bn128) parameters
BN254_U = 4965661367192848881
EIP196_P = 21888242871839275222246405745257275088696311157297823662689037894645226208583
EIP196_R = 21888242871839275222246405745257275088548364400416034343698204186575808495617
BN254_B = 3
BN254_G = (1, 2)


def bn_p(u: int) -> int:
    return 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1


def bn_t(u: int) -> int:
    return 6 * u**2 + 1


def bn_r(u: int) -> int:
    return 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1


def bn_y(u: int) -> int:
    return 6 * u**2 + 4 * u + 1


def bn_tw_q(u: int) -> int:
    return 12 * u**4 + 12 * u**3 + 10 * u**2 + 2 * u + 1


def bn_a(u: int) -> int:
    return 6 * u**2 + 2 * u + 1


def eisen_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    bases = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
        41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
    for sp in bases:
        if n == sp:
            return True
        if n % sp == 0:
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


def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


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
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    """Exact unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    assert k >= 0
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def exact_legendre_order(p: int, b: int) -> int:
    exp = (p - 1) // 2
    total = 1
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            total += 1
        elif pow(rhs, exp, p) == 1:
            total += 2
    return total


def find_affine_point_p3mod4(p: int, b: int, min_x: int = 1):
    assert p % 4 == 3
    for x in range(min_x, p):
        rhs = (pow(x, 3, p) + b) % p
        if rhs == 0:
            continue
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            return (x, y)
    raise RuntimeError(f"No point found for p={p}, b={b}")


def check_four_identities(u: int):
    p = bn_p(u)
    t = bn_t(u)
    r = bn_r(u)
    y = bn_y(u)
    q_tw = bn_tw_q(u)
    a = bn_a(u)
    tw_ord = p + 1 + t
    ok1 = (r == p + 1 - t)
    ok2 = (4 * p - t * t == 3 * y * y)
    ok3 = ((t - 2) ** 2 + 3 * y * y == 4 * r)
    ok4 = (tw_ord == 3 * q_tw)
    ok_eisen = (
        eisen_norm(a, y) == p
        and eisen_norm(a - 1, y) == r
        and 2 * a - y == t
        and eisen_norm(a + 1, y) == 3 * q_tw
    )
    return ok1 and ok2 and ok3 and ok4 and ok_eisen


def main():
    t0 = time.perf_counter()
    violations = 0

    # ------------------------------------------------------------------
    # 1. Ethereum BN254 (alt_bn128)
    # ------------------------------------------------------------------
    u = BN254_U
    p = bn_p(u)
    t = bn_t(u)
    r = bn_r(u)
    y = bn_y(u)
    q_tw = bn_tw_q(u)
    tw_ord = p + 1 + t

    eip196_match = (p == EIP196_P and r == EIP196_R)
    ids_bn254 = check_four_identities(u)
    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    p_mod_12 = p % 12
    r_mod_6 = r % 6
    tw_div3 = (tw_ord % 3 == 0 and tw_ord // 3 == q_tw)

    if not (eip196_match and ids_bn254 and p_prime and r_prime and p_mod_12 == 7 and r_mod_6 == 1 and tw_div3):
        violations += 1

    # Generator G = (1, 2) on E: y^2 = x^3 + 3 over F_p (unreduced scalar mul)
    g_on_curve = ec_on_curve(BN254_G, BN254_B, p)
    g_order_r = (
        ec_mul_unreduced(r, BN254_G, p) is None
        and ec_mul_unreduced(r - 1, BN254_G, p) == ec_neg(BN254_G, p)
    )
    if not (g_on_curve and g_order_r):
        violations += 1

    # Quadratic twist E_tw: y^2 = x^3 - 3 over F_p (valid since p = 3 mod 4 => -1 non-square)
    b_tw = (-BN254_B) % p
    neg1_nonsquare = (pow(p - 1, (p - 1) // 2, p) == p - 1)
    # Explicit F_p-rational 3-torsion point T3 = (0, sqrt(-3)) on E_tw
    y_t3 = pow(b_tw, (p + 1) // 4, p)
    T3 = (0, y_t3)
    t3_on_tw = ec_on_curve(T3, b_tw, p) and y_t3 != 0
    t3_order3 = (
        ec_mul_unreduced(3, T3, p) is None
        and ec_mul_unreduced(2, T3, p) == ec_neg(T3, p)
    )
    # Live affine point Q_tw with x >= 1 on E_tw killed by exact |E_tw| = p + 1 + t
    Q_tw = find_affine_point_p3mod4(p, b_tw, min_x=1)
    qtw_on_tw = ec_on_curve(Q_tw, b_tw, p)
    qtw_killed = (
        ec_mul_unreduced(tw_ord, Q_tw, p) is None
        and ec_mul_unreduced(tw_ord - 1, Q_tw, p) == ec_neg(Q_tw, p)
    )
    if not (neg1_nonsquare and t3_on_tw and t3_order3 and qtw_on_tw and qtw_killed):
        violations += 1

    # ------------------------------------------------------------------
    # 2. Five small prime-pair BN curves (exact O(p) Legendre counts)
    # ------------------------------------------------------------------
    small_seeds = []
    for mag in range(1, 30):
        for cand in (-mag, mag):
            ps = bn_p(cand)
            rs = bn_r(cand)
            if ps > 3 and ps % 4 == 3 and is_probable_prime(ps) and is_probable_prime(rs):
                small_seeds.append(cand)
                if len(small_seeds) == 5:
                    break
        if len(small_seeds) == 5:
            break
    assert len(small_seeds) == 5

    small_results = {}
    for idx, us in enumerate(small_seeds):
        ps = bn_p(us)
        ts = bn_t(us)
        rs = bn_r(us)
        qs = bn_tw_q(us)
        tws = ps + 1 + ts
        if not check_four_identities(us):
            violations += 1
        # Find smallest b >= 1 with exact Legendre #E_b(F_p) == r(us)
        b_match = None
        for b_cand in range(1, 50):
            if exact_legendre_order(ps, b_cand) == rs:
                b_match = b_cand
                break
        if b_match is None:
            violations += 1
            raise AssertionError(f"No BN curve found for u={us}")
        # Verify quadratic twist E_{-b_match}(F_p) has exact Legendre order p + 1 + t = 3 * q_tw
        ord_tw_exact = exact_legendre_order(ps, (-b_match) % ps)
        if ord_tw_exact != tws or ord_tw_exact != 3 * qs:
            violations += 1
        # Live generator check on E_b
        Gs = find_affine_point_p3mod4(ps, b_match, min_x=1)
        if ec_mul_unreduced(rs, Gs, ps) is not None or ec_mul_unreduced(rs - 1, Gs, ps) != ec_neg(Gs, ps):
            violations += 1
        tag = f"s{idx}"
        small_results[f"{tag}_u"] = us
        small_results[f"{tag}_p"] = ps
        small_results[f"{tag}_r"] = rs
        small_results[f"{tag}_b"] = b_match
        small_results[f"{tag}_tw_order"] = ord_tw_exact

    out = {
        "task_id": "T-9181",
        "bn254_u": str(u),
        "bn254_p": str(p),
        "bn254_r": str(r),
        "bn254_t": str(t),
        "bn254_y": str(y),
        "bn254_tw_order": str(tw_ord),
        "bn254_tw_q": str(q_tw),
        "bn254_p_bits": p.bit_length(),
        "bn254_r_bits": r.bit_length(),
        "eip196_match_ok": eip196_match,
        "bn254_four_identities_ok": ids_bn254,
        "bn254_p_prime_ok": p_prime,
        "bn254_r_prime_ok": r_prime,
        "bn254_g_on_curve_ok": g_on_curve,
        "bn254_g_order_r_unreduced_ok": g_order_r,
        "bn254_tw_div3_ok": tw_div3,
        "bn254_tw_t3_order3_ok": t3_on_tw and t3_order3,
        "bn254_tw_qtw_x": Q_tw[0],
        "bn254_tw_qtw_order_ok": qtw_on_tw and qtw_killed,
        "small_bn_curves_checked": len(small_seeds),
        "all_small_legendre_exact_ok": violations == 0,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": violations == 0,
    }
    out.update(small_results)
    assert violations == 0

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9181.py] BN254 ({p.bit_length()}-bit p, {r.bit_length()}-bit r) + "
        f"{len(small_seeds)} small BN curves verified, violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

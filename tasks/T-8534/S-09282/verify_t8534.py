#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8534:
Montgomery <-> Twisted Edwards birational isomorphism on Curve25519 / Ed25519
plus exhaustive small-field group-order preservation check (p = 1009).
"""

import json
import random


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


def legendre(a: int, p: int) -> int:
    r = pow(a % p, (p - 1) // 2, p)
    return -1 if r == p - 1 else r


def tonelli_shanks(n: int, p: int):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(n, q, p), pow(n, (q + 1) // 2, p)
    while t != 1:
        i, tmp = 1, (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, (b * b) % p, (t * b * b) % p, (r * b) % p
    return r


# =============================================================================
# Montgomery curve M_A : v^2 = u^3 + A*u^2 + u (B = 1)
# =============================================================================
def on_mont(P, A: int, p: int) -> bool:
    if P is None:
        return True
    u, v = P
    return (v * v - (u * u * u + A * u * u + u)) % p == 0


def mont_add(P, Q, A: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    u1, v1 = P
    u2, v2 = Q
    if u1 == u2:
        if (v1 + v2) % p == 0:
            return None
        lam = ((3 * u1 * u1 + 2 * A * u1 + 1) * pow((2 * v1) % p, -1, p)) % p
    else:
        lam = ((v2 - v1) * pow((u2 - u1) % p, -1, p)) % p
    u3 = (lam * lam - A - u1 - u2) % p
    v3 = (lam * (u1 - u3) - v1) % p
    return (u3, v3)


def mont_mul_unreduced(k: int, P, A: int, p: int):
    """Exact binary double-and-add with NO modular reduction of k."""
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = mont_add(R, Q, A, p)
        Q = mont_add(Q, Q, A, p)
        k >>= 1
    return R


# =============================================================================
# Twisted Edwards curve E_{-1, d} : -x^2 + y^2 = 1 + d*x^2*y^2
# =============================================================================
def on_edwards(P, d: int, p: int) -> bool:
    x, y = P
    return (-x * x + y * y - (1 + d * x * x * y * y)) % p == 0


def edwards_add(P, Q, d: int, p: int):
    x1, y1 = P
    x2, y2 = Q
    t = (d * x1 * x2 * y1 * y2) % p
    x3 = ((x1 * y2 + y1 * x2) * pow((1 + t) % p, -1, p)) % p
    y3 = ((y1 * y2 + x1 * x2) * pow((1 - t) % p, -1, p)) % p
    return (x3, y3)


def edwards_mul_unreduced(k: int, P, d: int, p: int):
    """Exact binary double-and-add with NO modular reduction of k."""
    R = (0, 1)
    Q = P
    while k > 0:
        if k & 1:
            R = edwards_add(R, Q, d, p)
        Q = edwards_add(Q, Q, d, p)
        k >>= 1
    return R


# =============================================================================
# Birational maps psi : M_A -> E_{-1, d} and psi_inv : E_{-1, d} -> M_A
# c = sqrt(-(A + 2)) mod p, d = -(A - 2)/(A + 2) mod p
# =============================================================================
def psi_mont_to_ed(P, c: int, p: int):
    if P is None:
        return (0, 1)
    u, v = P
    if u == 0 and v == 0:
        return (0, p - 1)
    x = (c * u * pow(v, -1, p)) % p
    y = ((u - 1) * pow((u + 1) % p, -1, p)) % p
    return (x, y)


def psi_inv_ed_to_mont(Q, c: int, p: int):
    x, y = Q
    if x == 0 and y == 1:
        return None
    if x == 0 and y == p - 1:
        return (0, 0)
    inv_1my = pow((1 - y) % p, -1, p)
    u = ((1 + y) * inv_1my) % p
    v = (c * (1 + y) * inv_1my * pow(x, -1, p)) % p
    return (u, v)


def run_small_exhaustive_check():
    """Exhaustive group-order and homomorphism check on p = 1009 Montgomery <-> Twisted Edwards."""
    p = 1009
    # Find small A with -(A+2) square and d = -(A-2)/(A+2) non-square (so E_{-1,d} is complete!)
    A_sel = None
    for A in range(3, 200):
        if (A * A - 4) % p == 0:
            continue
        if legendre(-(A + 2), p) != 1:
            continue
        d_cand = (-(A - 2) * pow(A + 2, -1, p)) % p
        if legendre(d_cand, p) == -1:
            A_sel = A
            break
    A = A_sel
    d = (-(A - 2) * pow(A + 2, -1, p)) % p
    c = tonelli_shanks(-(A + 2), p)

    # Enumerate ALL points on M_A(F_p) including O
    m_pts = [None]
    for u in range(p):
        rhs = (u * u * u + A * u * u + u) % p
        v = tonelli_shanks(rhs, p)
        if v is None:
            continue
        m_pts.append((u, v))
        if v != 0:
            m_pts.append((u, p - v))

    # Enumerate ALL points on E_{-1, d}(F_p)
    e_pts = []
    for x in range(p):
        den = (1 - d * x * x) % p
        if den == 0:
            continue
        rhs = ((1 + x * x) * pow(den, -1, p)) % p
        y = tonelli_shanks(rhs, p)
        if y is None:
            continue
        e_pts.append((x, y))
        if y != 0:
            e_pts.append((x, p - y))

    violations = 0
    order_match = (len(m_pts) == len(e_pts))
    if not order_match:
        violations += 1

    # Check u = -1 is NOT on M_A(F_p) (since (A-2) is non-square when -(A+2) square and d non-square)
    u_m1_absent = (legendre(A - 2, p) == -1)
    if not u_m1_absent:
        violations += 1

    # Exhaustive bijection check on all |M_A| points
    mapped_set = set()
    bijection_ok = 0
    for P in m_pts:
        Q = psi_mont_to_ed(P, c, p)
        if on_edwards(Q, d, p) and psi_inv_ed_to_mont(Q, c, p) == P:
            bijection_ok += 1
            mapped_set.add(Q)
        else:
            violations += 1
    if mapped_set != set(e_pts):
        violations += 1

    # Check homomorphism on 500 deterministic pairs across the full group (including O and 2-torsion)
    rng = random.Random(20261009)
    small_hom_checked = 500
    small_hom_passed = 0
    for idx in range(small_hom_checked):
        P = m_pts[idx % len(m_pts)]
        Q = m_pts[rng.randrange(len(m_pts))]
        lhs = psi_mont_to_ed(mont_add(P, Q, A, p), c, p)
        rhs = edwards_add(psi_mont_to_ed(P, c, p), psi_mont_to_ed(Q, c, p), d, p)
        if lhs == rhs:
            small_hom_passed += 1
        else:
            violations += 1

    return {
        "small_p": p,
        "small_A": A,
        "small_d": d,
        "small_mont_order": len(m_pts),
        "small_ed_order": len(e_pts),
        "small_order_match": order_match,
        "small_u_m1_absent": u_m1_absent,
        "small_bijection_passed": bijection_ok,
        "small_hom_checked": small_hom_checked,
        "small_hom_passed": small_hom_passed,
    }, violations


def main() -> None:
    violations = 0
    rng = random.Random(20261225)

    # Exact Curve25519 / Ed25519 constants derived inline from p and A = 486662
    p = (1 << 255) - 19
    A = 486662
    ell = (1 << 252) + 27742317777372353535851937790883648493

    if not is_prime(p) or not is_prime(ell):
        violations += 1

    # Derive d = -(A - 2) / (A + 2) mod p = -121665 / 121666 mod p
    d = (-(A - 2) * pow(A + 2, -1, p)) % p
    d_rfc = (-121665 * pow(121666, -1, p)) % p
    d_matches_rfc = (d == d_rfc)
    if not d_matches_rfc:
        violations += 1
    if legendre(-1, p) != 1 or legendre(d, p) != -1:
        violations += 1

    # Note: u = -1 gives v^2 = A - 2 = 486660; check whether u = -1 even exists over F_p
    u_m1_has_no_fp_point = (legendre(A - 2, p) == -1)
    if not u_m1_has_no_fp_point:
        violations += 1

    # Compute c = sqrt(-486664) mod p and RFC 7748 basepoint G_M = (9, v_9)
    c = tonelli_shanks(-(A + 2), p)
    if c is None or (c * c + A + 2) % p != 0:
        violations += 1

    u9 = 9
    v9_rhs = (u9 * u9 * u9 + A * u9 * u9 + u9) % p
    v9 = tonelli_shanks(v9_rhs, p)
    # RFC 7748 Sec 4.1 canonical v_9 = 14781619447589544791020593568409986887264606134616475288964881837755586237401
    v9_rfc = 14781619447589544791020593568409986887264606134616475288964881837755586237401
    if v9 != v9_rfc:
        v9 = p - v9
    if v9 != v9_rfc:
        violations += 1
    G_M = (u9, v9)
    if not on_mont(G_M, A, p):
        violations += 1

    # RFC 8032 basepoint B_E = (Bx, 4/5 mod p) with even Bx
    By_rfc = (4 * pow(5, -1, p)) % p
    Bx_sq = ((By_rfc * By_rfc - 1) * pow((d * By_rfc * By_rfc + 1) % p, -1, p)) % p
    Bx_rfc = tonelli_shanks(Bx_sq, p)
    if Bx_rfc % 2 != 0:
        Bx_rfc = p - Bx_rfc
    if Bx_rfc != 15112221349535400772501151409588531511454012693041857206046113283949847762202:
        violations += 1
    B_E = (Bx_rfc, By_rfc)
    if not on_edwards(B_E, d, p):
        violations += 1

    # Fix the sign of c = ±sqrt(-486664) so that psi(G_M) = B_E
    if psi_mont_to_ed(G_M, c, p) != B_E:
        c = p - c
    basepoint_forward_ok = (psi_mont_to_ed(G_M, c, p) == B_E)
    basepoint_inverse_ok = (psi_inv_ed_to_mont(B_E, c, p) == G_M)
    if not (basepoint_forward_ok and basepoint_inverse_ok):
        violations += 1

    # Certify unreduced prime subgroup order ell on BOTH Curve25519 and Ed25519
    neg_GM = (G_M[0], (-G_M[1]) % p)
    neg_BE = ((-B_E[0]) % p, B_E[1])
    mont_ell_is_O = (mont_mul_unreduced(ell, G_M, A, p) is None)
    mont_ell_m1_is_neg = (mont_mul_unreduced(ell - 1, G_M, A, p) == neg_GM)
    ed_ell_is_O = (edwards_mul_unreduced(ell, B_E, d, p) == (0, 1))
    ed_ell_m1_is_neg = (edwards_mul_unreduced(ell - 1, B_E, d, p) == neg_BE)
    if not (mont_ell_is_O and mont_ell_m1_is_neg and ed_ell_is_O and ed_ell_m1_is_neg):
        violations += 1

    # (b) 200 random prime-subgroup pairs: round-trip & homomorphism
    n_pairs = 200
    rt_forward_passed = 0
    rt_inverse_passed = 0
    hom_passed = 0
    hom_inv_passed = 0

    for _ in range(n_pairs):
        k1 = rng.randrange(1, ell)
        k2 = rng.randrange(1, ell)
        P = mont_mul_unreduced(k1, G_M, A, p)
        Q = mont_mul_unreduced(k2, G_M, A, p)
        pP = psi_mont_to_ed(P, c, p)
        pQ = psi_mont_to_ed(Q, c, p)
        if on_edwards(pP, d, p) and on_edwards(pQ, d, p) and psi_inv_ed_to_mont(pP, c, p) == P and psi_inv_ed_to_mont(pQ, c, p) == Q:
            rt_forward_passed += 1
        else:
            violations += 1
        if psi_mont_to_ed(psi_inv_ed_to_mont(pP, c, p), c, p) == pP:
            rt_inverse_passed += 1
        else:
            violations += 1
        P_plus_Q = mont_add(P, Q, A, p)
        pP_plus_pQ = edwards_add(pP, pQ, d, p)
        if psi_mont_to_ed(P_plus_Q, c, p) == pP_plus_pQ:
            hom_passed += 1
        else:
            violations += 1
        if psi_inv_ed_to_mont(pP_plus_pQ, c, p) == P_plus_Q:
            hom_inv_passed += 1
        else:
            violations += 1

    # Edge cases including doubling, negation, identity, 2-torsion (0,0)<->(0,-1), 4-torsion u=1 <-> (sqrt(-1),0)
    T2_M = (0, 0)
    v_t4 = tonelli_shanks(A + 2, p)
    T4_M = (1, v_t4)
    edge_pairs = [
        (None, None),
        (G_M, None),
        (None, G_M),
        (G_M, G_M),
        (G_M, neg_GM),
        (T2_M, T2_M),
        (T2_M, G_M),
        (T4_M, T4_M),
        (T4_M, G_M),
    ]
    edge_passed = 0
    for P, Q in edge_pairs:
        if not on_mont(P, A, p) or not on_mont(Q, A, p):
            violations += 1
            continue
        pP = psi_mont_to_ed(P, c, p)
        pQ = psi_mont_to_ed(Q, c, p)
        ok_rt = (psi_inv_ed_to_mont(pP, c, p) == P and psi_inv_ed_to_mont(pQ, c, p) == Q)
        ok_hom = (psi_mont_to_ed(mont_add(P, Q, A, p), c, p) == edwards_add(pP, pQ, d, p))
        if ok_rt and ok_hom:
            edge_passed += 1
        else:
            violations += 1

    # (c) 50 random 252-bit scalars: exact scalar-multiplication transport psi([k]G) == [k]psi(G)
    n_scalars = 50
    scalar_forward_passed = 0
    scalar_inverse_passed = 0
    for _ in range(n_scalars):
        # Strictly 252-bit scalar in [2^251, ell - 1]
        k = rng.randrange(1 << 251, ell)
        kG_M = mont_mul_unreduced(k, G_M, A, p)
        kB_E = edwards_mul_unreduced(k, B_E, d, p)
        if psi_mont_to_ed(kG_M, c, p) == kB_E:
            scalar_forward_passed += 1
        else:
            violations += 1
        if psi_inv_ed_to_mont(kB_E, c, p) == kG_M:
            scalar_inverse_passed += 1
        else:
            violations += 1

    # Small prime-field exhaustive order-preservation check
    small_res, small_v = run_small_exhaustive_check()
    violations += small_v

    result = {
        "task_id": "T-8534",
        "A": A,
        "d_matches_rfc": d_matches_rfc,
        "u_m1_has_no_fp_point": u_m1_has_no_fp_point,
        "basepoint_forward_ok": basepoint_forward_ok,
        "basepoint_inverse_ok": basepoint_inverse_ok,
        "mont_ell_is_O": mont_ell_is_O,
        "mont_ell_m1_is_neg": mont_ell_m1_is_neg,
        "ed_ell_is_O": ed_ell_is_O,
        "ed_ell_m1_is_neg": ed_ell_m1_is_neg,
        "random_pairs": n_pairs,
        "rt_forward_passed": rt_forward_passed,
        "rt_inverse_passed": rt_inverse_passed,
        "hom_passed": hom_passed,
        "hom_inv_passed": hom_inv_passed,
        "edge_pairs": len(edge_pairs),
        "edge_passed": edge_passed,
        "scalars_252b": n_scalars,
        "scalar_forward_passed": scalar_forward_passed,
        "scalar_inverse_passed": scalar_inverse_passed,
        "c_sqrt_neg486664_hex": hex(c),
        "Bx_hex": hex(Bx_rfc),
        "By_hex": hex(By_rfc),
        "violations": violations,
        "all_passed": violations == 0,
    }
    result.update(small_res)

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

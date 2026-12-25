#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8524:
Hisil-Wong-Carter-Dawson extended twisted Edwards (X:Y:Z:T) unified addition
(8M + 1D uncached / 8M cached, a = -1) and 4M + 4S doubling on p = 1009 and Ed25519.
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


def on_edwards_affine(P, d: int, p: int) -> bool:
    x, y = P
    lhs = (-x * x + y * y) % p
    rhs = (1 + d * x * x * y * y) % p
    return lhs == rhs


def edwards_affine_add(P, Q, d: int, p: int):
    x1, y1 = P
    x2, y2 = Q
    t = (d * x1 * x2 * y1 * y2) % p
    x3 = (x1 * y2 + y1 * x2) * pow((1 + t) % p, -1, p) % p
    y3 = (y1 * y2 + x1 * x2) * pow((1 - t) % p, -1, p) % p
    return (x3, y3)


def to_ext(P, p: int, scale: int = 1):
    x, y = P
    X = (x * scale) % p
    Y = (y * scale) % p
    Z = scale % p
    T = (x * y % p) * scale % p
    return (X, Y, Z, T)


def to_aff(E, p: int):
    X, Y, Z, T = E
    if Z % p == 0:
        return None
    if (X * Y - T * Z) % p != 0:
        return None
    iz = pow(Z, -1, p)
    return (X * iz % p, Y * iz % p)


def hwcd3_add(P1, P2, k: int, p: int):
    """HWCD (2008) Sec 3.1 unified complete addition (a = -1): 8M + 1D, 0S, 0 branches."""
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A = ((Y1 - X1) * (Y2 - X2)) % p  # M1
    B = ((Y1 + X1) * (Y2 + X2)) % p  # M2
    T12 = (T1 * T2) % p              # M3
    C = (T12 * k) % p                # 1D (k = 2*d)
    ZZ = (Z1 * Z2) % p               # M4
    D = (ZZ + ZZ) % p                # add (2*Z1*Z2)
    E = (B - A) % p
    F = (D - C) % p
    G = (D + C) % p
    H = (B + A) % p
    X3 = (E * F) % p                 # M5
    Y3 = (G * H) % p                 # M6
    T3 = (E * H) % p                 # M7
    Z3 = (F * G) % p                 # M8
    return (X3, Y3, Z3, T3)


def hwcd3_add_instrumented(P1, P2, k: int, p: int):
    """Same as hwcd3_add with explicit M, S, D counters."""
    m_cnt = 0
    s_cnt = 0
    d_cnt = 0
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A = ((Y1 - X1) * (Y2 - X2)) % p; m_cnt += 1
    B = ((Y1 + X1) * (Y2 + X2)) % p; m_cnt += 1
    T12 = (T1 * T2) % p; m_cnt += 1
    C = (T12 * k) % p; d_cnt += 1
    ZZ = (Z1 * Z2) % p; m_cnt += 1
    D = (ZZ + ZZ) % p
    E = (B - A) % p
    F = (D - C) % p
    G = (D + C) % p
    H = (B + A) % p
    X3 = (E * F) % p; m_cnt += 1
    Y3 = (G * H) % p; m_cnt += 1
    T3 = (E * H) % p; m_cnt += 1
    Z3 = (F * G) % p; m_cnt += 1
    return (X3, Y3, Z3, T3), m_cnt, s_cnt, d_cnt


def hwcd3_add_cached_instrumented(P1, P2_cached, p: int):
    """HWCD Sec 3.1 unified complete addition with cached P2 = (Y2-X2, Y2+X2, 2*Z2, 2*d*T2): strictly 8M, 0D, 0S."""
    m_cnt = 0
    s_cnt = 0
    d_cnt = 0
    X1, Y1, Z1, T1 = P1
    YmX2, YpX2, Z2_2, kT2 = P2_cached
    A = ((Y1 - X1) * YmX2) % p; m_cnt += 1
    B = ((Y1 + X1) * YpX2) % p; m_cnt += 1
    C = (T1 * kT2) % p; m_cnt += 1
    D = (Z1 * Z2_2) % p; m_cnt += 1
    E = (B - A) % p
    F = (D - C) % p
    G = (D + C) % p
    H = (B + A) % p
    X3 = (E * F) % p; m_cnt += 1
    Y3 = (G * H) % p; m_cnt += 1
    T3 = (E * H) % p; m_cnt += 1
    Z3 = (F * G) % p; m_cnt += 1
    return (X3, Y3, Z3, T3), m_cnt, s_cnt, d_cnt


def hwcd4_dedicated_add(P1, P2, p: int):
    """HWCD (2008) Sec 3.2 dedicated 8M+0D addition (NOT complete: fails on P=Q, P=-Q, P=O)."""
    X1, Y1, Z1, T1 = P1
    X2, Y2, Z2, T2 = P2
    A = ((Y1 - X1) * (Y2 + X2)) % p
    B = ((Y1 + X1) * (Y2 - X2)) % p
    C = (2 * Z1 * T2) % p
    D = (2 * T1 * Z2) % p
    E = (D + C) % p
    F = (B - A) % p
    G = (B + A) % p
    H = (D - C) % p
    return ((E * F) % p, (G * H) % p, (F * G) % p, (E * H) % p)


def hwcd_dbl(P1, p: int):
    """HWCD (2008) Sec 3.3 dedicated doubling (a = -1): 4M + 4S, 0D, 0 branches."""
    X1, Y1, Z1, _ = P1
    A = (X1 * X1) % p                    # S1
    B = (Y1 * Y1) % p                    # S2
    ZZ = (Z1 * Z1) % p                   # S3
    C = (ZZ + ZZ) % p
    D = (-A) % p                         # a*A = -A
    XY = (X1 + Y1) % p
    E = (XY * XY - A - B) % p            # S4
    G = (D + B) % p
    F = (G - C) % p
    H = (D - B) % p
    X3 = (E * F) % p                     # M1
    Y3 = (G * H) % p                     # M2
    T3 = (E * H) % p                     # M3
    Z3 = (F * G) % p                     # M4
    return (X3, Y3, Z3, T3)


def hwcd_dbl_instrumented(P1, p: int):
    m_cnt = 0
    s_cnt = 0
    d_cnt = 0
    X1, Y1, Z1, _ = P1
    A = (X1 * X1) % p; s_cnt += 1
    B = (Y1 * Y1) % p; s_cnt += 1
    ZZ = (Z1 * Z1) % p; s_cnt += 1
    C = (ZZ + ZZ) % p
    D = (-A) % p
    XY = (X1 + Y1) % p
    E = (XY * XY - A - B) % p; s_cnt += 1
    G = (D + B) % p
    F = (G - C) % p
    H = (D - B) % p
    X3 = (E * F) % p; m_cnt += 1
    Y3 = (G * H) % p; m_cnt += 1
    T3 = (E * H) % p; m_cnt += 1
    Z3 = (F * G) % p; m_cnt += 1
    return (X3, Y3, Z3, T3), m_cnt, s_cnt, d_cnt


def ext_mul_unreduced(scalar: int, P, k: int, p: int, use_dedicated_dbl: bool = True):
    """Unreduced binary double-and-add (NO modular reduction of scalar)."""
    R = (0, 1, 1, 0)
    Q = P
    while scalar > 0:
        if scalar & 1:
            R = hwcd3_add(R, Q, k, p)
        Q = hwcd_dbl(Q, p) if use_dedicated_dbl else hwcd3_add(Q, Q, k, p)
        scalar >>= 1
    return R


def main() -> None:
    violations = 0
    rng = random.Random(20261225)

    # =========================================================================
    # Part 1: Exhaustive verification on p = 1009, a = -1, non-square d = 11
    # =========================================================================
    p_s = 1009
    d_s = 11
    k_s = (2 * d_s) % p_s
    if not is_prime(p_s) or legendre(-1, p_s) != 1 or legendre(d_s, p_s) != -1:
        violations += 1

    pts_s = []
    for x in range(p_s):
        num = (1 + x * x) % p_s
        den = (1 - d_s * x * x) % p_s
        if den == 0:
            continue
        rhs = (num * pow(den, -1, p_s)) % p_s
        y = tonelli_shanks(rhs, p_s)
        if y is None:
            continue
        if y == 0:
            pts_s.append((x, 0))
        else:
            pts_s.append((x, y))
            pts_s.append((x, p_s - y))

    n_s = len(pts_s)
    # Use nontrivial random Z scales for every point on p = 1009
    ext_s = [to_ext(P, p_s, rng.randrange(1, p_s)) for P in pts_s]
    O_ext = (0, 1, 1, 0)

    small_pairs_checked = 0
    small_pairs_passed = 0
    small_dbl_except_passed = 0
    small_neg_except_passed = 0
    small_id_except_passed = 0
    small_xy_tz_passed = 0

    for i in range(n_s):
        Pi = pts_s[i]
        Ei = ext_s[i]
        for j in range(n_s):
            Pj = pts_s[j]
            Ej = ext_s[j]
            R = hwcd3_add(Ei, Ej, k_s, p_s)
            small_pairs_checked += 1
            if (R[0] * R[1] - R[2] * R[3]) % p_s == 0 and R[2] % p_s != 0:
                small_xy_tz_passed += 1
            else:
                violations += 1
            aff_R = to_aff(R, p_s)
            aff_ref = edwards_affine_add(Pi, Pj, d_s, p_s)
            if aff_R == aff_ref:
                small_pairs_passed += 1
            else:
                violations += 1
        # Exceptional sub-tallies: P + P, P + (-P), P + O
        R_pp = to_aff(hwcd3_add(Ei, Ei, k_s, p_s), p_s)
        if R_pp == edwards_affine_add(Pi, Pi, d_s, p_s):
            small_dbl_except_passed += 1
        else:
            violations += 1
        neg_Pi = ((-Pi[0]) % p_s, Pi[1])
        R_pn = to_aff(hwcd3_add(Ei, to_ext(neg_Pi, p_s, rng.randrange(1, p_s)), k_s, p_s), p_s)
        if R_pn == (0, 1):
            small_neg_except_passed += 1
        else:
            violations += 1
        R_po = to_aff(hwcd3_add(Ei, O_ext, k_s, p_s), p_s)
        if R_po == Pi:
            small_id_except_passed += 1
        else:
            violations += 1

    # Dedicated doubling on all n_s points
    small_ded_dbl_passed = 0
    for i in range(n_s):
        R_d = hwcd_dbl(ext_s[i], p_s)
        if to_aff(R_d, p_s) == edwards_affine_add(pts_s[i], pts_s[i], d_s, p_s):
            small_ded_dbl_passed += 1
        else:
            violations += 1

    # Contrast: HWCD Sec 3.2 dedicated 8M+0D fails completeness
    hwcd4_dbl_z0_failures = sum(1 for i in range(n_s) if hwcd4_dedicated_add(ext_s[i], ext_s[i], p_s)[2] == 0)
    hwcd4_id_z0_failures = sum(1 for i in range(n_s) if hwcd4_dedicated_add(ext_s[i], O_ext, p_s)[2] == 0)

    # =========================================================================
    # Part 2: Exact RFC 8032 Ed25519 verification
    # =========================================================================
    p_ed = (1 << 255) - 19
    d_ed = (-121665 * pow(121666, -1, p_ed)) % p_ed
    k_ed = (2 * d_ed) % p_ed
    ell = (1 << 252) + 27742317777372353535851937790883648493

    if not is_prime(p_ed) or not is_prime(ell):
        violations += 1
    if legendre(-1, p_ed) != 1 or legendre(d_ed, p_ed) != -1:
        violations += 1

    # RFC 8032 basepoint B
    By = (4 * pow(5, -1, p_ed)) % p_ed
    Bx_sq = ((By * By - 1) * pow((d_ed * By * By + 1) % p_ed, -1, p_ed)) % p_ed
    Bx = tonelli_shanks(Bx_sq, p_ed)
    if Bx % 2 != 0:
        Bx = p_ed - Bx
    B_aff = (Bx, By)
    if Bx != 15112221349535400772501151409588531511454012693041857206046113283949847762202:
        violations += 1
    if not on_edwards_affine(B_aff, d_ed, p_ed):
        violations += 1

    B_ext = to_ext(B_aff, p_ed, 1)

    # Instrument operation counts on Ed25519
    R_test, add_m, add_s, add_d = hwcd3_add_instrumented(B_ext, B_ext, k_ed, p_ed)
    B_cached = (
        (B_ext[1] - B_ext[0]) % p_ed,
        (B_ext[1] + B_ext[0]) % p_ed,
        (2 * B_ext[2]) % p_ed,
        (k_ed * B_ext[3]) % p_ed,
    )
    R_cached, cached_m, cached_s, cached_d = hwcd3_add_cached_instrumented(B_ext, B_cached, p_ed)
    R_dbl, dbl_m, dbl_s, dbl_d = hwcd_dbl_instrumented(B_ext, p_ed)
    if to_aff(R_test, p_ed) != to_aff(R_cached, p_ed) or to_aff(R_test, p_ed) != to_aff(R_dbl, p_ed):
        violations += 1
    if (add_m, add_s, add_d) != (8, 0, 1):
        violations += 1
    if (cached_m, cached_s, cached_d) != (8, 0, 0):
        violations += 1
    if (dbl_m, dbl_s, dbl_d) != (4, 4, 0):
        violations += 1

    # Verify 200 random Ed25519 pairs with nontrivial projective Z
    ed_random_pairs = 200
    ed_random_passed = 0
    ed_cached_passed = 0
    ed_dbl_passed = 0
    ed_xy_tz_passed = 0

    for _ in range(ed_random_pairs):
        s1 = rng.randrange(1, ell)
        s2 = rng.randrange(1, ell)
        P1_ext = ext_mul_unreduced(s1, B_ext, k_ed, p_ed, use_dedicated_dbl=True)
        P2_ext = ext_mul_unreduced(s2, B_ext, k_ed, p_ed, use_dedicated_dbl=True)
        P1_aff = to_aff(P1_ext, p_ed)
        P2_aff = to_aff(P2_ext, p_ed)
        if P1_aff is None or P2_aff is None:
            violations += 1
            continue
        if not on_edwards_affine(P1_aff, d_ed, p_ed) or not on_edwards_affine(P2_aff, d_ed, p_ed):
            violations += 1
            continue
        # Rescale by random projective Z
        E1 = to_ext(P1_aff, p_ed, rng.randrange(2, p_ed))
        E2 = to_ext(P2_aff, p_ed, rng.randrange(2, p_ed))
        R_sum = hwcd3_add(E1, E2, k_ed, p_ed)
        if (R_sum[0] * R_sum[1] - R_sum[2] * R_sum[3]) % p_ed == 0 and R_sum[2] % p_ed != 0:
            ed_xy_tz_passed += 1
        else:
            violations += 1
        aff_ref = edwards_affine_add(P1_aff, P2_aff, d_ed, p_ed)
        if to_aff(R_sum, p_ed) == aff_ref:
            ed_random_passed += 1
        else:
            violations += 1
        # Cached addition check
        E2_c = ((E2[1] - E2[0]) % p_ed, (E2[1] + E2[0]) % p_ed, (2 * E2[2]) % p_ed, (k_ed * E2[3]) % p_ed)
        R_c, cm, cs, cd = hwcd3_add_cached_instrumented(E1, E2_c, p_ed)
        if to_aff(R_c, p_ed) == aff_ref and (cm, cs, cd) == (8, 0, 0):
            ed_cached_passed += 1
        else:
            violations += 1
        # Dedicated doubling vs unified P1+P1 vs affine
        R_d1 = hwcd_dbl(E1, p_ed)
        R_u1 = hwcd3_add(E1, E1, k_ed, p_ed)
        aff_2 = edwards_affine_add(P1_aff, P1_aff, d_ed, p_ed)
        if to_aff(R_d1, p_ed) == aff_2 and to_aff(R_u1, p_ed) == aff_2:
            ed_dbl_passed += 1
        else:
            violations += 1

    # Ed25519 edge cases: O+O, B+O, O+B, B+B, B+(-B), 2-torsion (0,-1), 4-torsion (sqrt(-1), 0)
    sqrt_m1 = tonelli_shanks(p_ed - 1, p_ed)
    O_ed = (0, 1)
    T2_ed = (0, p_ed - 1)
    T4_ed = (sqrt_m1, 0)
    neg_B = ((-Bx) % p_ed, By)
    edge_pairs = [
        (O_ed, O_ed),
        (B_aff, O_ed),
        (O_ed, B_aff),
        (B_aff, B_aff),
        (B_aff, neg_B),
        (T2_ed, T2_ed),
        (T4_ed, T4_ed),
        (T4_ed, B_aff),
        (T2_ed, B_aff),
    ]
    ed_edge_passed = 0
    for P1, P2 in edge_pairs:
        if not on_edwards_affine(P1, d_ed, p_ed) or not on_edwards_affine(P2, d_ed, p_ed):
            violations += 1
            continue
        E1 = to_ext(P1, p_ed, rng.randrange(2, p_ed))
        E2 = to_ext(P2, p_ed, rng.randrange(2, p_ed))
        R = hwcd3_add(E1, E2, k_ed, p_ed)
        if to_aff(R, p_ed) == edwards_affine_add(P1, P2, d_ed, p_ed):
            ed_edge_passed += 1
        else:
            violations += 1

    # Unreduced [ell]B = O and [ell - 1]B = -B via BOTH dedicated doubling and unified-only doubling
    ell_B_ded = to_aff(ext_mul_unreduced(ell, B_ext, k_ed, p_ed, use_dedicated_dbl=True), p_ed)
    ell_m1_B_ded = to_aff(ext_mul_unreduced(ell - 1, B_ext, k_ed, p_ed, use_dedicated_dbl=True), p_ed)
    ell_B_uni = to_aff(ext_mul_unreduced(ell, B_ext, k_ed, p_ed, use_dedicated_dbl=False), p_ed)
    ed_ell_B_is_O_ded = (ell_B_ded == O_ed)
    ed_ell_m1_B_is_negB = (ell_m1_B_ded == neg_B)
    ed_ell_B_is_O_uni = (ell_B_uni == O_ed)
    if not (ed_ell_B_is_O_ded and ed_ell_m1_B_is_negB and ed_ell_B_is_O_uni):
        violations += 1

    result = {
        "task_id": "T-8524",
        "small_p": p_s,
        "small_d": d_s,
        "small_order": n_s,
        "small_pairs_checked": small_pairs_checked,
        "small_pairs_passed": small_pairs_passed,
        "small_xy_tz_passed": small_xy_tz_passed,
        "small_dbl_except_passed": small_dbl_except_passed,
        "small_neg_except_passed": small_neg_except_passed,
        "small_id_except_passed": small_id_except_passed,
        "small_ded_dbl_passed": small_ded_dbl_passed,
        "hwcd4_dbl_z0_failures": hwcd4_dbl_z0_failures,
        "hwcd4_id_z0_failures": hwcd4_id_z0_failures,
        "hwcd3_uncached_M": add_m,
        "hwcd3_uncached_S": add_s,
        "hwcd3_uncached_D": add_d,
        "hwcd3_cached_M": cached_m,
        "hwcd3_cached_S": cached_s,
        "hwcd3_cached_D": cached_d,
        "hwcd_dbl_M": dbl_m,
        "hwcd_dbl_S": dbl_s,
        "hwcd_dbl_D": dbl_d,
        "ed25519_random_pairs": ed_random_pairs,
        "ed25519_random_passed": ed_random_passed,
        "ed25519_cached_passed": ed_cached_passed,
        "ed25519_dbl_passed": ed_dbl_passed,
        "ed25519_xy_tz_passed": ed_xy_tz_passed,
        "ed25519_edge_checked": len(edge_pairs),
        "ed25519_edge_passed": ed_edge_passed,
        "ed25519_ell_B_is_O_ded": ed_ell_B_is_O_ded,
        "ed25519_ell_m1_B_is_negB": ed_ell_m1_B_is_negB,
        "ed25519_ell_B_is_O_uni": ed_ell_B_is_O_uni,
        "ed25519_Bx_hex": hex(Bx),
        "ed25519_ell_hex": hex(ell),
        "violations": violations,
        "all_passed": violations == 0,
    }

    print(f"ECDLP_RESULT_JSON: {json.dumps(result, sort_keys=True)}")
    if violations != 0:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

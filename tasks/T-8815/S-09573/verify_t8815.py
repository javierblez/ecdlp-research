#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8815 (ECDLP.R383.H3):
Montgomery 2-torsion (0, 0), 4-torsion characterization at x = +-1,
xDBL numerator/denominator identities, and cofactor-4 / cofactor-8 structure.

Verifies:
  1. Across 25 prime Montgomery curves M_{A,B}: B*y^2 = x^3 + A*x^2 + x
     over distinct primes p in [1009, 2500] (spanning all three 2/4-torsion
     regimes: only x=+1, only x=-1, both x=+-1, and neither with full E[2]):
     - Exact group order #M_{A,B}(F_p) via direct point counting satisfies
       4 | #M_{A,B}(F_p) on 25/25 curves;
     - (0, 0) lies on M_{A,B} and has exact order 2;
     - Whenever (A + 2)/B is a quadratic residue, explicitly constructs
       P_+ = (1, sqrt((A+2)/B)) and verifies [2]P_+ = (0, 0) and [4]P_+ = O;
     - Whenever (A - 2)/B is a quadratic residue, explicitly constructs
       P_- = (-1, sqrt((A-2)/B)) and verifies [2]P_- = (0, 0) and [4]P_- = O;
     - Whenever both (A +- 2)/B are non-residues, explicitly exhibits all
       3 rational 2-torsion points (0, 0), (x_+, 0), (x_-, 0) proving
       E[2] ~= (Z/2Z)^2;
     - Verifies 4*B*y^2 == 4*x*(x^2 + A*x + 1) and affine x([2]P) ==
       (x^2 - 1)^2 / (4*x*(x^2 + A*x + 1)) on 50 points per curve (1,250 pts).
  2. Exact Curve25519 (cofactor 8: #M = 8 * ell_25519) and Curve448
     (cofactor 4: #M = 4 * ell_448):
     - Certifies (0, 0) has order 2;
     - Explicitly exhibits rational 4-torsion at x = +-1 (x = 1 on Curve25519,
       x = -1 on Curve448) with [2]P_4 = (0, 0) and [4]P_4 = O;
     - Certifies unreduced [ell]G = O and [ell - 1]G = -G on both standard
       basepoints plus an explicit order-8 point on Curve25519.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON. Finite arithmetic
verification only; makes no ECDLP complexity or cryptographic security claim.
"""
import json
import sys
import time

SEED = 8815
NUM_SMALL_CURVES = 25
XDBL_CHECKS_PER_CURVE = 50

# Curve25519: y^2 = x^3 + 486662*x^2 + x over p = 2^255 - 19
C25519_P = (1 << 255) - 19
C25519_A = 486662
C25519_B = 1
C25519_ELL = (1 << 252) + 27742317777372353535851937790883648493
C25519_GX = 9

# Curve448: y^2 = x^3 + 156326*x^2 + x over p = 2^448 - 2^224 - 1
C448_P = (1 << 448) - (1 << 224) - 1
C448_A = 156326
C448_B = 1
C448_ELL = (1 << 446) - 0x8335DC163BB124B65129C96FDE933D8D723A70AADC873D6D54A7BB0D
C448_GX = 5


def is_prime_small(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def tonelli_shanks(n, p):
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
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def on_mont(pt, A, B, p):
    if pt is None:
        return True
    x, y = pt
    return (B * y * y - (x * x * x + A * x * x + x)) % p == 0


def mont_add(P1, P2, A, B, p):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        num = (3 * x1 * x1 + 2 * A * x1 + 1) % p
        den = (2 * B * y1) % p
        lam = (num * pow(den, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (B * lam * lam - A - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mont_mul_unreduced(k, pt, A, B, p):
    """Unreduced binary double-and-add scalar multiplication."""
    res = None
    addend = pt
    n = k
    while n > 0:
        if n & 1:
            res = mont_add(res, addend, A, B, p)
        addend = mont_add(addend, addend, A, B, p)
        n >>= 1
    return res


def enumerate_mont_points(A, B, p):
    """Exact group order and list of affine points on B*y^2 = x^3 + A*x^2 + x."""
    invB = pow(B, -1, p)
    pts = []
    for x in range(p):
        rhs = (x * x * x + A * x * x + x) % p
        y = tonelli_shanks((rhs * invB) % p, p)
        if y is not None:
            pts.append((x, y))
            if y != 0:
                pts.append((x, p - y))
    return len(pts) + 1, pts


def build_25_curves():
    """Deterministically pick 25 distinct primes p >= 1009 with varied (A, B)
    covering all four (QR((A+2)/B), QR((A-2)/B)) regimes."""
    primes = []
    n = 1009
    while len(primes) < NUM_SMALL_CURVES:
        if is_prime_small(n):
            primes.append(n)
        n += 2
    curves = []
    for idx, p in enumerate(primes):
        target_regime = idx % 4  # 0: (+only), 1: (-only), 2: (both -> 8|N), 3: (neither -> full E[2])
        B = 1 + (idx % 5)
        invB = pow(B, -1, p)
        chosen = None
        for A in range(3, p):
            if (A * A - 4) % p == 0:
                continue
            qr_pos = (pow(((A + 2) * invB) % p, (p - 1) // 2, p) == 1)
            qr_neg = (pow(((A - 2) * invB) % p, (p - 1) // 2, p) == 1)
            if target_regime == 0 and qr_pos and not qr_neg:
                chosen = (p, A, B)
                break
            if target_regime == 1 and not qr_pos and qr_neg:
                chosen = (p, A, B)
                break
            if target_regime == 2 and qr_pos and qr_neg:
                chosen = (p, A, B)
                break
            if target_regime == 3 and not qr_pos and not qr_neg:
                chosen = (p, A, B)
                break
        assert chosen is not None
        curves.append(chosen)
    return curves


def main():
    t0 = time.perf_counter()
    violations = 0

    curves = build_25_curves()
    div4_ok = 0
    div8_count = 0
    origin_order2_ok = 0
    pos1_qr_curves = 0
    pos1_order4_ok = 0
    neg1_qr_curves = 0
    neg1_order4_ok = 0
    both_qr_curves = 0
    neither_qr_full_e2_ok = 0
    xdbl_den_ok = 0
    xdbl_x_ok = 0

    for p, A, B in curves:
        if not is_prime_small(p) or (B * (A * A - 4)) % p == 0:
            violations += 1
            continue
        invB = pow(B, -1, p)
        order, aff_pts = enumerate_mont_points(A, B, p)
        if order % 4 == 0:
            div4_ok += 1
        else:
            violations += 1
        if order % 8 == 0:
            div8_count += 1

        # (0, 0) on curve and exact order 2
        O2 = (0, 0)
        if on_mont(O2, A, B, p) and mont_add(O2, O2, A, B, p) is None:
            origin_order2_ok += 1
        else:
            violations += 1

        # Explicit 4-torsion at x = +1 when (A + 2)/B is QR
        y_pos = tonelli_shanks(((A + 2) * invB) % p, p)
        if y_pos is not None:
            pos1_qr_curves += 1
            Pp = (1, y_pos)
            dPp = mont_add(Pp, Pp, A, B, p)
            qPp = mont_add(dPp, dPp, A, B, p)
            if on_mont(Pp, A, B, p) and dPp == O2 and qPp is None:
                pos1_order4_ok += 1
            else:
                violations += 1

        # Explicit 4-torsion at x = -1 when (A - 2)/B is QR
        y_neg = tonelli_shanks(((A - 2) * invB) % p, p)
        if y_neg is not None:
            neg1_qr_curves += 1
            Pm = (p - 1, y_neg)
            dPm = mont_add(Pm, Pm, A, B, p)
            qPm = mont_add(dPm, dPm, A, B, p)
            if on_mont(Pm, A, B, p) and dPm == O2 and qPm is None:
                neg1_order4_ok += 1
            else:
                violations += 1

        if y_pos is not None and y_neg is not None:
            both_qr_curves += 1
            # When both x=+1 and x=-1 have 4-torsion, (A^2-4) is a square too, so full E[2] + order-4 => 8 | order
            if order % 8 != 0:
                violations += 1

        if y_pos is None and y_neg is None:
            # A^2 - 4 must be a quadratic residue giving two additional 2-torsion points
            s_disc = tonelli_shanks((A * A - 4) % p, p)
            inv2 = (p + 1) // 2
            if s_disc is not None:
                xr1 = ((-A + s_disc) * inv2) % p
                xr2 = ((-A - s_disc) * inv2) % p
                T1 = (xr1, 0)
                T2 = (xr2, 0)
                if (
                    xr1 != 0
                    and xr2 != 0
                    and xr1 != xr2
                    and on_mont(T1, A, B, p)
                    and on_mont(T2, A, B, p)
                    and mont_add(T1, T1, A, B, p) is None
                    and mont_add(T2, T2, A, B, p) is None
                    and mont_add(T1, T2, A, B, p) == O2
                ):
                    neither_qr_full_e2_ok += 1
                else:
                    violations += 1
            else:
                violations += 1

        # Verify 4*B*y^2 == 4*x*(x^2 + A*x + 1) and affine xDBL formula on 50 points
        tested = 0
        for pt in aff_pts:
            x, y = pt
            if y == 0:
                continue
            lhs = (4 * B * y * y) % p
            rhs = (4 * x * (x * x + A * x + 1)) % p
            if lhs == rhs:
                xdbl_den_ok += 1
            else:
                violations += 1
            dbl = mont_add(pt, pt, A, B, p)
            x_num = pow((x * x - 1) % p, 2, p)
            x_formula = (x_num * pow(rhs, -1, p)) % p
            if dbl is not None and dbl[0] == x_formula:
                xdbl_x_ok += 1
            else:
                violations += 1
            tested += 1
            if tested == XDBL_CHECKS_PER_CURVE:
                break
        if tested != XDBL_CHECKS_PER_CURVE:
            violations += 1

    # Curve25519 (cofactor 8) verification
    c25519_origin_ok = (
        on_mont((0, 0), C25519_A, C25519_B, C25519_P)
        and mont_add((0, 0), (0, 0), C25519_A, C25519_B, C25519_P) is None
    )
    y25519_p1 = tonelli_shanks(C25519_A + 2, C25519_P)
    y25519_m1 = tonelli_shanks(C25519_A - 2, C25519_P)
    c25519_pos1_order4_ok = False
    if y25519_p1 is not None:
        P4_25519 = (1, y25519_p1)
        dP4 = mont_add(P4_25519, P4_25519, C25519_A, C25519_B, C25519_P)
        qP4 = mont_add(dP4, dP4, C25519_A, C25519_B, C25519_P)
        c25519_pos1_order4_ok = (
            on_mont(P4_25519, C25519_A, C25519_B, C25519_P)
            and dP4 == (0, 0)
            and qP4 is None
        )
    # Find explicit order-8 point on Curve25519 via [ell_25519]Q for small x
    c25519_order8_found = False
    for x_try in range(2, 50):
        rhs = (pow(x_try, 3, C25519_P) + C25519_A * x_try * x_try + x_try) % C25519_P
        y_try = tonelli_shanks(rhs, C25519_P)
        if y_try is not None:
            T8 = mont_mul_unreduced(C25519_ELL, (x_try, y_try), C25519_A, C25519_B, C25519_P)
            if T8 is not None:
                T4 = mont_add(T8, T8, C25519_A, C25519_B, C25519_P)
                T2 = mont_add(T4, T4, C25519_A, C25519_B, C25519_P)
                T0 = mont_add(T2, T2, C25519_A, C25519_B, C25519_P)
                if T2 == (0, 0) and T0 is None and T4[0] == 1:
                    c25519_order8_found = True
                    break
    gy25519 = tonelli_shanks(
        (C25519_GX**3 + C25519_A * C25519_GX**2 + C25519_GX) % C25519_P, C25519_P
    )
    G25519 = (C25519_GX, gy25519)
    c25519_unreduced_ellG_ok = (
        mont_mul_unreduced(C25519_ELL, G25519, C25519_A, C25519_B, C25519_P) is None
        and mont_mul_unreduced(C25519_ELL - 1, G25519, C25519_A, C25519_B, C25519_P)
        == (G25519[0], (-G25519[1]) % C25519_P)
    )

    # Curve448 (cofactor 4) verification
    c448_origin_ok = (
        on_mont((0, 0), C448_A, C448_B, C448_P)
        and mont_add((0, 0), (0, 0), C448_A, C448_B, C448_P) is None
    )
    y448_p1 = tonelli_shanks(C448_A + 2, C448_P)
    y448_m1 = tonelli_shanks(C448_A - 2, C448_P)
    c448_xpm1_order4_ok = False
    c448_order4_x = 0
    if y448_p1 is not None:
        P4_448 = (1, y448_p1)
        c448_order4_x = 1
    elif y448_m1 is not None:
        P4_448 = (C448_P - 1, y448_m1)
        c448_order4_x = -1
    else:
        P4_448 = None
    if P4_448 is not None:
        dP4 = mont_add(P4_448, P4_448, C448_A, C448_B, C448_P)
        qP4 = mont_add(dP4, dP4, C448_A, C448_B, C448_P)
        c448_xpm1_order4_ok = (
            on_mont(P4_448, C448_A, C448_B, C448_P)
            and dP4 == (0, 0)
            and qP4 is None
        )
    gy448 = tonelli_shanks(
        (C448_GX**3 + C448_A * C448_GX**2 + C448_GX) % C448_P, C448_P
    )
    G448 = (C448_GX, gy448)
    c448_unreduced_ellG_ok = (
        mont_mul_unreduced(C448_ELL, G448, C448_A, C448_B, C448_P) is None
        and mont_mul_unreduced(C448_ELL - 1, G448, C448_A, C448_B, C448_P)
        == (G448[0], (-G448[1]) % C448_P)
    )

    if not (
        c25519_origin_ok
        and c25519_pos1_order4_ok
        and (y25519_m1 is None)
        and c25519_order8_found
        and c25519_unreduced_ellG_ok
        and c448_origin_ok
        and c448_xpm1_order4_ok
        and c448_unreduced_ellG_ok
    ):
        violations += 1

    out = {
        "task": "T-8815",
        "theorem": "ECDLP.R383.H3",
        "seed": SEED,
        "small_curves_tested": len(curves),
        "small_curves_div4_ok": div4_ok,
        "small_curves_div8_count": div8_count,
        "origin_order2_ok": origin_order2_ok,
        "pos1_qr_curves": pos1_qr_curves,
        "pos1_order4_ok": pos1_order4_ok,
        "neg1_qr_curves": neg1_qr_curves,
        "neg1_order4_ok": neg1_order4_ok,
        "both_qr_curves": both_qr_curves,
        "neither_qr_full_e2_ok": neither_qr_full_e2_ok,
        "xdbl_den_checks_ok": xdbl_den_ok,
        "xdbl_x_formula_checks_ok": xdbl_x_ok,
        "c25519_origin_order2_ok": c25519_origin_ok,
        "c25519_pos1_order4_ok": c25519_pos1_order4_ok,
        "c25519_neg1_is_qr": (y25519_m1 is not None),
        "c25519_order8_cofactor_ok": c25519_order8_found,
        "c25519_unreduced_ellG_ok": c25519_unreduced_ellG_ok,
        "c448_origin_order2_ok": c448_origin_ok,
        "c448_order4_x_coord": c448_order4_x,
        "c448_xpm1_order4_ok": c448_xpm1_order4_ok,
        "c448_unreduced_ellG_ok": c448_unreduced_ellG_ok,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and div4_ok == NUM_SMALL_CURVES
            and origin_order2_ok == NUM_SMALL_CURVES
            and pos1_order4_ok == pos1_qr_curves
            and neg1_order4_ok == neg1_qr_curves
            and xdbl_den_ok == NUM_SMALL_CURVES * XDBL_CHECKS_PER_CURVE
            and xdbl_x_ok == NUM_SMALL_CURVES * XDBL_CHECKS_PER_CURVE
        ),
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8815 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()

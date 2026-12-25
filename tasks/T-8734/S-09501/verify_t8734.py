#!/usr/bin/env python3
r"""Pure-stdlib deterministic verifier for T-8734 (R409J0.1).

Verifies Renes-Costello-Batina (2015) Algorithm 7 complete projective addition
for a = 0 short Weierstrass curves E_b : Y^2 Z = X^3 + b Z^3 (b3 = 3*b):
  1. Exhaustively over all N^2 = 967^2 = 935,089 ordered pairs (P, Q) on the
     prime-order j = 0 curve E_{11}(F_{1009}) (p = 1009, b = 11, prime order
     N = 967), checking curve preservation, exact coordinate-wise commutativity,
     non-degeneracy (X3, Y3, Z3) != (0, 0, 0), and exact match to affine group
     law across all cases (O+O, O+P/P+O, P+P, P+(-P), general P+Q), plus 200
     random scaled projective pairs.
  2. On exact secp256k1 (y^2 = x^3 + 7): unreduced [n]G = O and [n-1]G = -G via
     Algorithm 7, all 4 edge cases (O+O, O+P/P+O, P+P, P+(-P)), and 200 random
     projective pairs (non-unit Z) verified against affine addition, curve
     equation, and coordinate-wise commutativity.

Emits flat, deterministic, timing-free ECDLP_RESULT_JSON.
"""
import json
import random
import sys
import time

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_G = (SECP_GX, SECP_GY)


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


def rcb_add7(P1, P2, b3, p):
    """Renes-Costello-Batina Algorithm 7 (a = 0, b3 = 3*b mod p)."""
    X1, Y1, Z1 = P1
    X2, Y2, Z2 = P2
    t0 = (X1 * X2) % p
    t1 = (Y1 * Y2) % p
    t2 = (Z1 * Z2) % p
    t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % p
    t4 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % p
    Y3 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % p
    t0 = (t0 + t0 + t0) % p
    t2 = (b3 * t2) % p
    Z3 = (t1 + t2) % p
    t1 = (t1 - t2) % p
    Y3 = (b3 * Y3) % p
    X3 = (t3 * t1 - t4 * Y3) % p
    Y3 = (t1 * Z3 + Y3 * t0) % p
    Z3 = (Z3 * t4 + t0 * t3) % p
    return (X3, Y3, Z3)


def on_curve_proj(P, b, p):
    X, Y, Z = P
    return (Y * Y * Z - (X * X * X + b * Z * Z * Z)) % p == 0


def proj_to_aff(P, p):
    X, Y, Z = P
    if Z == 0:
        if X == 0 and Y != 0:
            return None
        return ("INVALID", X, Y, Z)
    inv = pow(Z, -1, p)
    return ((X * inv) % p, (Y * inv) % p)


def aff_add(A, B, p):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def aff_neg(A, p):
    if A is None:
        return None
    return (A[0], (-A[1]) % p)


def rcb_scalar_mul(k, P, b3, p):
    """Unreduced MSB-first binary double-and-add using RCB Algorithm 7 only."""
    if k == 0:
        return (0, 1, 0)
    R = (0, 1, 0)
    Q = P
    for bit in bin(k)[2:]:
        R = rcb_add7(R, R, b3, p)
        if bit == "1":
            R = rcb_add7(R, Q, b3, p)
    return R


def enumerate_curve_j0(p, b):
    pts = [(0, 1, 0)]
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            pts.append((x, 0, 1))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            # Find sqrt via Tonelli/search (p = 1009 is small)
            for y in range(1, (p + 1) // 2):
                if (y * y) % p == rhs:
                    pts.append((x, y, 1))
                    pts.append((x, p - y, 1))
                    break
    return pts


def main():
    t_start = time.perf_counter()
    violations = 0
    rng = random.Random(8734)

    # Part 1: Exhaustive verification on prime-order E_{11}(F_{1009})
    p_small = 1009
    b_small = 11
    b3_small = (3 * b_small) % p_small
    pts = enumerate_curve_j0(p_small, b_small)
    n_small = len(pts)
    n_small_prime = is_prime_small(n_small)
    if not (n_small == 967 and n_small_prime):
        violations += 1

    # Precompute and verify modular inverse table for fast exact affine check
    inv_tab = [0] * p_small
    for z in range(1, p_small):
        inv_tab[z] = pow(z, -1, p_small)
        if (z * inv_tab[z]) % p_small != 1:
            violations += 1

    # Certify small-curve generator unreduced via Algorithm 7
    G_small = pts[1]
    small_order_ok = (
        proj_to_aff(rcb_scalar_mul(n_small, G_small, b3_small, p_small), p_small) is None
        and proj_to_aff(rcb_scalar_mul(n_small - 1, G_small, b3_small, p_small), p_small)
        == aff_neg((G_small[0], G_small[1]), p_small)
    )
    if not small_order_ok:
        violations += 1

    # Exhaustive check of all N^2 = 935,089 ordered pairs (P, Q)
    aff_pts = [None if P[2] == 0 else (P[0], P[1]) for P in pts]
    pairs_total = 0
    pairs_on_curve = 0
    pairs_nondeg = 0
    pairs_comm = 0
    pairs_match_aff = 0
    edge_oo = 0
    edge_id = 0
    edge_dbl = 0
    edge_inv = 0

    for i in range(n_small):
        P1 = pts[i]
        a1 = aff_pts[i]
        X1, Y1, Z1 = P1
        for j in range(n_small):
            P2 = pts[j]
            a2 = aff_pts[j]
            X2, Y2, Z2 = P2

            # Direct RCB Algorithm 7
            t0 = (X1 * X2) % p_small
            t1 = (Y1 * Y2) % p_small
            t2 = (Z1 * Z2) % p_small
            t3 = ((X1 + Y1) * (X2 + Y2) - (t0 + t1)) % p_small
            t4 = ((Y1 + Z1) * (Y2 + Z2) - (t1 + t2)) % p_small
            Y3 = ((X1 + Z1) * (X2 + Z2) - (t0 + t2)) % p_small
            t0 = (t0 + t0 + t0) % p_small
            t2 = (b3_small * t2) % p_small
            Z3 = (t1 + t2) % p_small
            t1 = (t1 - t2) % p_small
            Y3 = (b3_small * Y3) % p_small
            X3 = (t3 * t1 - t4 * Y3) % p_small
            Y3 = (t1 * Z3 + Y3 * t0) % p_small
            Z3 = (Z3 * t4 + t0 * t3) % p_small

            pairs_total += 1
            if (Y3 * Y3 * Z3 - (X3 * X3 * X3 + b_small * Z3 * Z3 * Z3)) % p_small == 0:
                pairs_on_curve += 1
            else:
                violations += 1
            if X3 != 0 or Y3 != 0 or Z3 != 0:
                pairs_nondeg += 1
            else:
                violations += 1

            # Commutativity (verify P2 + P1 equals P1 + P2 coordinate-wise)
            if j <= i:
                if rcb_add7(P2, P1, b3_small, p_small) == (X3, Y3, Z3):
                    pairs_comm += 1 if i == j else 2
                else:
                    violations += 1

            # Affine reference comparison
            if a1 is None:
                ref = a2
            elif a2 is None:
                ref = a1
            else:
                x1, y1 = a1
                x2, y2 = a2
                if x1 == x2:
                    if (y1 + y2) % p_small == 0:
                        ref = None
                    else:
                        lam = (3 * x1 * x1 * inv_tab[(2 * y1) % p_small]) % p_small
                        xr = (lam * lam - x1 - x2) % p_small
                        yr = (lam * (x1 - xr) - y1) % p_small
                        ref = (xr, yr)
                else:
                    lam = ((y2 - y1) * inv_tab[(x2 - x1) % p_small]) % p_small
                    xr = (lam * lam - x1 - x2) % p_small
                    yr = (lam * (x1 - xr) - y1) % p_small
                    ref = (xr, yr)

            if Z3 == 0:
                got = None if (X3 == 0 and Y3 != 0) else ("BAD",)
            else:
                iz = inv_tab[Z3]
                got = ((X3 * iz) % p_small, (Y3 * iz) % p_small)

            if got == ref:
                pairs_match_aff += 1
            else:
                violations += 1

            # Tally edge-case categories
            if i == 0 and j == 0:
                edge_oo += 1
            elif i == 0 or j == 0:
                edge_id += 1
            elif i == j:
                edge_dbl += 1
            elif a1[0] == a2[0] and (a1[1] + a2[1]) % p_small == 0:
                edge_inv += 1

    # 200 random scaled projective pairs on E_{11}(F_{1009})
    small_scaled_ok = 0
    for _ in range(200):
        P1 = pts[rng.randrange(n_small)]
        P2 = pts[rng.randrange(n_small)]
        s1 = rng.randrange(1, p_small)
        s2 = rng.randrange(1, p_small)
        P1s = ((s1 * P1[0]) % p_small, (s1 * P1[1]) % p_small, (s1 * P1[2]) % p_small)
        P2s = ((s2 * P2[0]) % p_small, (s2 * P2[1]) % p_small, (s2 * P2[2]) % p_small)
        R_un = rcb_add7(P1, P2, b3_small, p_small)
        R_sc = rcb_add7(P1s, P2s, b3_small, p_small)
        scale = (s1 * s1 * s2 * s2) % p_small
        expected_sc = ((scale * R_un[0]) % p_small, (scale * R_un[1]) % p_small, (scale * R_un[2]) % p_small)
        if R_sc == expected_sc and on_curve_proj(R_sc, b_small, p_small):
            small_scaled_ok += 1
        else:
            violations += 1

    # Part 2: Exact secp256k1 verification
    b_secp = 7
    b3_secp = 21
    G_proj = (SECP_GX, SECP_GY, 1)
    O_proj = (0, 1, 0)

    secp_g_on_curve = on_curve_proj(G_proj, b_secp, SECP_P)
    secp_nG = rcb_scalar_mul(SECP_N, G_proj, b3_secp, SECP_P)
    secp_nm1G = rcb_scalar_mul(SECP_N - 1, G_proj, b3_secp, SECP_P)
    secp_g_order_unreduced = (
        proj_to_aff(secp_nG, SECP_P) is None
        and proj_to_aff(secp_nm1G, SECP_P) == aff_neg(SECP_G, SECP_P)
    )
    if not (secp_g_on_curve and secp_g_order_unreduced):
        violations += 1

    # Edge case 1: O + O
    R_oo = rcb_add7(O_proj, O_proj, b3_secp, SECP_P)
    secp_edge_oo_ok = (R_oo == (0, 1, 0) and on_curve_proj(R_oo, b_secp, SECP_P))
    if not secp_edge_oo_ok:
        violations += 1

    # Generate 20 random secp256k1 points for edge cases 2, 3, 4
    secp_edge_id_ok = 0
    secp_edge_dbl_ok = 0
    secp_edge_inv_ok = 0
    for _ in range(20):
        k = rng.randrange(1, SECP_N)
        P_proj = rcb_scalar_mul(k, G_proj, b3_secp, SECP_P)
        P_aff = proj_to_aff(P_proj, SECP_P)
        neg_P_proj = (P_proj[0], (-P_proj[1]) % SECP_P, P_proj[2])

        # Edge case 2: O + P and P + O
        R_op = rcb_add7(O_proj, P_proj, b3_secp, SECP_P)
        R_po = rcb_add7(P_proj, O_proj, b3_secp, SECP_P)
        if (
            R_op == R_po
            and on_curve_proj(R_op, b_secp, SECP_P)
            and proj_to_aff(R_op, SECP_P) == P_aff
        ):
            secp_edge_id_ok += 1
        else:
            violations += 1

        # Edge case 3: P + P
        R_dbl = rcb_add7(P_proj, P_proj, b3_secp, SECP_P)
        if (
            on_curve_proj(R_dbl, b_secp, SECP_P)
            and proj_to_aff(R_dbl, SECP_P) == aff_add(P_aff, P_aff, SECP_P)
        ):
            secp_edge_dbl_ok += 1
        else:
            violations += 1

        # Edge case 4: P + (-P)
        R_inv = rcb_add7(P_proj, neg_P_proj, b3_secp, SECP_P)
        R_inv_rev = rcb_add7(neg_P_proj, P_proj, b3_secp, SECP_P)
        if (
            R_inv == R_inv_rev
            and R_inv[0] == 0
            and R_inv[2] == 0
            and R_inv[1] != 0
            and on_curve_proj(R_inv, b_secp, SECP_P)
            and proj_to_aff(R_inv, SECP_P) is None
        ):
            secp_edge_inv_ok += 1
        else:
            violations += 1

    # 200 random projective pairs on secp256k1
    secp_pairs_total = 200
    secp_pairs_on_curve = 0
    secp_pairs_comm = 0
    secp_pairs_match_aff = 0
    # Build a pool of 25 random points so 200 random pairs are fast (<1s)
    pool = []
    for _ in range(25):
        k = rng.randrange(1, SECP_N)
        P_proj = rcb_scalar_mul(k, G_proj, b3_secp, SECP_P)
        pool.append((P_proj, proj_to_aff(P_proj, SECP_P)))

    for _ in range(secp_pairs_total):
        P1_base, a1 = pool[rng.randrange(len(pool))]
        P2_base, a2 = pool[rng.randrange(len(pool))]
        s1 = rng.randrange(1, SECP_P)
        s2 = rng.randrange(1, SECP_P)
        P1 = ((s1 * P1_base[0]) % SECP_P, (s1 * P1_base[1]) % SECP_P, (s1 * P1_base[2]) % SECP_P)
        P2 = ((s2 * P2_base[0]) % SECP_P, (s2 * P2_base[1]) % SECP_P, (s2 * P2_base[2]) % SECP_P)
        R12 = rcb_add7(P1, P2, b3_secp, SECP_P)
        R21 = rcb_add7(P2, P1, b3_secp, SECP_P)
        if on_curve_proj(R12, b_secp, SECP_P) and (R12[0] or R12[1] or R12[2]):
            secp_pairs_on_curve += 1
        else:
            violations += 1
        if R12 == R21:
            secp_pairs_comm += 1
        else:
            violations += 1
        if proj_to_aff(R12, SECP_P) == aff_add(a1, a2, SECP_P):
            secp_pairs_match_aff += 1
        else:
            violations += 1

    ok = (
        violations == 0
        and n_small_prime
        and small_order_ok
        and pairs_total == n_small * n_small
        and pairs_on_curve == pairs_total
        and pairs_nondeg == pairs_total
        and pairs_comm == pairs_total
        and pairs_match_aff == pairs_total
        and small_scaled_ok == 200
        and secp_g_on_curve
        and secp_g_order_unreduced
        and secp_edge_oo_ok
        and secp_edge_id_ok == 20
        and secp_edge_dbl_ok == 20
        and secp_edge_inv_ok == 20
        and secp_pairs_on_curve == secp_pairs_total
        and secp_pairs_comm == secp_pairs_total
        and secp_pairs_match_aff == secp_pairs_total
    )

    out = {
        "task": "T-8734",
        "small_p": p_small,
        "small_b": b_small,
        "small_order": n_small,
        "small_order_prime": n_small_prime,
        "small_g_order_unreduced": small_order_ok,
        "small_pairs_total": pairs_total,
        "small_pairs_on_curve": pairs_on_curve,
        "small_pairs_nondeg": pairs_nondeg,
        "small_pairs_comm": pairs_comm,
        "small_pairs_match_aff": pairs_match_aff,
        "small_edge_oo": edge_oo,
        "small_edge_id": edge_id,
        "small_edge_dbl": edge_dbl,
        "small_edge_inv": edge_inv,
        "small_scaled_homogeneity_ok": small_scaled_ok,
        "secp_g_on_curve": secp_g_on_curve,
        "secp_g_order_unreduced": secp_g_order_unreduced,
        "secp_edge_oo_ok": secp_edge_oo_ok,
        "secp_edge_id_ok": secp_edge_id_ok,
        "secp_edge_dbl_ok": secp_edge_dbl_ok,
        "secp_edge_inv_ok": secp_edge_inv_ok,
        "secp_pairs_total": secp_pairs_total,
        "secp_pairs_on_curve": secp_pairs_on_curve,
        "secp_pairs_comm": secp_pairs_comm,
        "secp_pairs_match_aff": secp_pairs_match_aff,
        "violations": violations,
        "ok": ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t_start
    print(f"Completed T-8734 verification in {elapsed:.3f}s")
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not ok:
        sys.exit(1)


if __name__ == "__main__":
    main()

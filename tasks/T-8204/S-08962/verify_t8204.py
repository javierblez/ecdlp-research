#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8204 (ECDLP.R358.H2):
Dual Velu 2-isogeny composition phi_hat(phi(P)) = [2]P on Curve25519
(Montgomery form E_{A, B} : y^2 = x^3 + 486662*x^2 + x over p = 2^255 - 19).

Verifies:
1. Exact Curve25519 parameters (p = 2^255 - 19, A = 486662, B = 1, prime subgroup order L,
   standard basepoint G with u = 9), certifying G on curve, genuinely unreduced [L]G = O
   and [L - 1]G = -G, and 2-torsion kernel point T2 = (0, 0) satisfies [2]T2 = O.
2. Codomain 2-isogenous curve E' = E_{-2A, A^2 - 4B} : Y^2 = X^3 - 2*A*X^2 + (A^2 - 4)*X.
3. Across 50 deterministic random Curve25519 points P_k = [s_k]G:
   - Exact H2 cleared-numerator & doubling identities equal (x^2 - B)^2 (mod p) (50/50);
   - Forward 2-isogeny Q = phi(P) lies on E' (50/50);
   - Dual composition phi_hat(phi(P)) == [2]P in BOTH x and y coordinates (50/50);
   - Reverse composition phi(phi_hat(Q)) == [2]Q on E' in BOTH X and Y coordinates (50/50);
   - Kernel translation invariance phi(P + (0, 0)) == phi(P) (50/50);
   - Group homomorphism phi(P_i + P_j) == phi(P_i) + phi(P_j) on 25/25 disjoint pairs.
"""

import hashlib
import json

P = (1 << 255) - 19
A = 486662
B = 1
A_COD = (-2 * A) % P
B_COD = (A * A - 4 * B) % P
L = (1 << 252) + 27742317777372353535851937790883648493
SQRT_M1 = pow(2, (P - 1) // 4, P)


def sqrt_mod_p(u):
    u %= P
    if u == 0:
        return 0
    r = pow(u, (P + 3) // 8, P)
    if (r * r - u) % P == 0:
        return r
    r = (r * SQRT_M1) % P
    if (r * r - u) % P == 0:
        return r
    return None


def on_mont(pt, a_c, b_c):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + a_c * x * x + b_c * x)) % P == 0


def mont_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def mont_dbl(pt, a_c, b_c):
    if pt is None:
        return None
    x, y = pt
    if y == 0:
        return None
    lam = ((3 * x * x + 2 * a_c * x + b_c) * pow((2 * y) % P, P - 2, P)) % P
    x3 = (lam * lam - a_c - 2 * x) % P
    y3 = (lam * (x - x3) - y) % P
    return (x3, y3)


def mont_add(p1, p2, a_c, b_c):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        return mont_dbl(p1, a_c, b_c)
    lam = ((y2 - y1) * pow((x2 - x1) % P, P - 2, P)) % P
    x3 = (lam * lam - a_c - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def mont_smul_unreduced(k, pt, a_c, b_c):
    """Unreduced binary scalar multiplication (never reduces k mod L)."""
    assert k >= 0
    acc = None
    cur = pt
    n = k
    while n > 0:
        if n & 1:
            acc = mont_add(acc, cur, a_c, b_c)
        cur = mont_dbl(cur, a_c, b_c)
        n >>= 1
    return acc


def phi(pt):
    """Forward Velu 2-isogeny E_{A, B} -> E_{-2A, A^2 - 4B} with kernel {O, (0, 0)}."""
    if pt is None:
        return None
    x, y = pt
    if x == 0:
        return None
    invx = pow(x, P - 2, P)
    invx2 = (invx * invx) % P
    X = ((x * x + A * x + B) * invx) % P
    Y = (y * (x * x - B) % P * invx2) % P
    return (X, Y)


def phi_hat(pt):
    """Dual Velu 2-isogeny E_{-2A, A^2 - 4B} -> E_{A, B}."""
    if pt is None:
        return None
    X, Y = pt
    if X == 0:
        return None
    inv4X = pow((4 * X) % P, P - 2, P)
    inv8X2 = pow((8 * X * X) % P, P - 2, P)
    x = ((X * X - 2 * A * X + B_COD) * inv4X) % P
    y = (Y * (X * X - B_COD) % P * inv8X2) % P
    return (x, y)


def main():
    # 1. Certify Curve25519 basepoint G (u = 9) and unreduced [L]G = O, [L - 1]G = -G
    gx = 9
    gy = sqrt_mod_p(gx**3 + A * gx**2 + B * gx)
    assert gy is not None
    G = (gx, gy)
    T2 = (0, 0)
    assert on_mont(G, A, B)
    assert on_mont(T2, A, B)
    assert mont_dbl(T2, A, B) is None
    assert phi(T2) is None

    lG = mont_smul_unreduced(L, G, A, B)
    lm1G = mont_smul_unreduced(L - 1, G, A, B)
    assert lG is None
    assert lm1G == mont_neg(G)

    n_tests = 50
    h2_ok = 0
    phi_on_codomain_ok = 0
    comp_eq_dbl_ok = 0
    rev_comp_eq_dbl_ok = 0
    kernel_inv_ok = 0
    hom_ok = 0

    pts = []
    for idx in range(n_tests):
        dig = hashlib.sha256(f"T-8204-C25519-{idx}".encode()).digest()
        s = (int.from_bytes(dig, "big") % (L - 1)) + 1
        Pt = mont_smul_unreduced(s, G, A, B)
        assert Pt is not None and on_mont(Pt, A, B)
        pts.append(Pt)
        x, y = Pt

        # H2 cleared numerator and doubling identity
        num_hat = (
            pow((x * x + A * x + B) % P, 2, P)
            - 2 * A * x * (x * x + A * x + B)
            + B_COD * x * x
        ) % P
        num_dbl = (
            pow((3 * x * x + 2 * A * x + B) % P, 2, P)
            - 4 * (A + 2 * x) * y * y
        ) % P
        target = pow((x * x - B) % P, 2, P)
        assert num_hat == target and num_dbl == target
        h2_ok += 1

        # Forward image on E'
        Q = phi(Pt)
        assert Q is not None and on_mont(Q, A_COD, B_COD)
        phi_on_codomain_ok += 1

        # Exact dual composition phi_hat(phi(P)) == [2]P in both (x, y)
        R = phi_hat(Q)
        dblP = mont_dbl(Pt, A, B)
        assert R == dblP
        comp_eq_dbl_ok += 1

        # Exact reverse composition phi(phi_hat(Q)) == [2]Q in both (X, Y)
        assert phi(R) == mont_dbl(Q, A_COD, B_COD)
        rev_comp_eq_dbl_ok += 1

        # Kernel translation invariance phi(P + (0, 0)) == phi(P)
        assert phi(mont_add(Pt, T2, A, B)) == Q
        kernel_inv_ok += 1

    # Group homomorphism phi(P1 + P2) == phi(P1) + phi(P2) across 25 pairs
    for idx in range(25):
        P1 = pts[2 * idx]
        P2 = pts[2 * idx + 1]
        assert phi(mont_add(P1, P2, A, B)) == mont_add(phi(P1), phi(P2), A_COD, B_COD)
        hom_ok += 1

    result = {
        "task_id": "T-8204",
        "theorem": "ECDLP.R358.H2",
        "curve": "Curve25519",
        "p_hex": hex(P),
        "A": A,
        "B": B,
        "basepoint_on_curve": on_mont(G, A, B),
        "unreduced_LG_eq_O": lG is None,
        "unreduced_Lm1G_eq_negG": lm1G == mont_neg(G),
        "kernel_T2_annihilated": phi(T2) is None,
        "points_tested": n_tests,
        "h2_identities_ok": h2_ok,
        "phi_on_codomain_ok": phi_on_codomain_ok,
        "dual_comp_eq_double_xy_ok": comp_eq_dbl_ok,
        "reverse_comp_eq_double_xy_ok": rev_comp_eq_dbl_ok,
        "kernel_invariance_ok": kernel_inv_ok,
        "homomorphism_pairs_ok": hom_ok,
        "violations": 0,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

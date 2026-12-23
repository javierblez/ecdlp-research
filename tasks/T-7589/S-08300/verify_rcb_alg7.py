#!/usr/bin/env python3
"""
Exact Renes-Costello-Batina (RCB) Algorithm 7 exception-free verifier
across secp256k1 (b = 7), Pallas (b = 5), and Vesta (b = 5).

Pure Python 3 standard library only, 100% self-contained, < 30s runtime.
Reference: Renes, Costello, Batina (EUROCRYPT 2016, ePrint 2015/1060),
Algorithm 7: Complete, projective point addition for prime-order short
Weierstrass curves E_b / F_p : Y^2 * Z = X^3 + b * Z^3 (a = 0).
Cost: 12M + 2m_{3b} + 19a, ZERO conditional branches.
"""

import ast
import hashlib
import inspect
import json
import time


# =============================================================================
# 1. Exact RCB Algorithm 7 (12M + 2m_{3b}, ZERO conditional branches)
# =============================================================================

def rcb_add(P, Q, b3, p):
    """Renes-Costello-Batina Algorithm 7 for a = 0 short Weierstrass curves.

    Inputs:
      P = (X1, Y1, Z1), Q = (X2, Y2, Z2) in projective coordinates mod p
      b3 = (3 * b) % p
      p  = prime field modulus
    Returns:
      (X3, Y3, Z3) = P + Q in projective coordinates mod p.
    Strictly straight-line: 12 general multiplications + 2 multiplications by b3,
    zero inversions, zero conditional branches.
    """
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q

    t0 = (X1 * X2) % p              # M1:  X1 * X2
    t1 = (Y1 * Y2) % p              # M2:  Y1 * Y2
    t2 = (Z1 * Z2) % p              # M3:  Z1 * Z2
    t3 = (X1 + Y1) % p
    t4 = (X2 + Y2) % p
    t3 = (t3 * t4) % p              # M4:  (X1 + Y1)(X2 + Y2)
    t4 = (t0 + t1) % p
    t3 = (t3 - t4) % p              #      X1*Y2 + X2*Y1
    t4 = (Y1 + Z1) % p
    X3 = (Y2 + Z2) % p
    t4 = (t4 * X3) % p              # M5:  (Y1 + Z1)(Y2 + Z2)
    X3 = (t1 + t2) % p
    t4 = (t4 - X3) % p              #      Y1*Z2 + Y2*Z1
    X3 = (X1 + Z1) % p
    Y3 = (X2 + Z2) % p
    X3 = (X3 * Y3) % p              # M6:  (X1 + Z1)(X2 + Z2)
    Y3 = (t0 + t2) % p
    Y3 = (X3 - Y3) % p              #      X1*Z2 + X2*Z1
    X3 = (t0 + t0) % p              #      2*X1*X2
    t0 = (X3 + t0) % p              #      3*X1*X2
    t2 = (b3 * t2) % p              # m1:  3*b*Z1*Z2
    Z3 = (t1 + t2) % p              #      Y1*Y2 + 3*b*Z1*Z2
    t1 = (t1 - t2) % p              #      Y1*Y2 - 3*b*Z1*Z2
    Y3 = (b3 * Y3) % p              # m2:  3*b*(X1*Z2 + X2*Z1)
    X3 = (t4 * Y3) % p              # M7:  3*b*(Y1*Z2 + Y2*Z1)(X1*Z2 + X2*Z1)
    t2 = (t3 * t1) % p              # M8:  (X1*Y2 + X2*Y1)(Y1*Y2 - 3*b*Z1*Z2)
    X3 = (t2 - X3) % p              #      X3
    Y3 = (Y3 * t0) % p              # M9:  9*b*X1*X2*(X1*Z2 + X2*Z1)
    t1 = (t1 * Z3) % p              # M10: (Y1*Y2 - 3*b*Z1*Z2)(Y1*Y2 + 3*b*Z1*Z2)
    Y3 = (t1 + Y3) % p              #      Y3
    t0 = (t0 * t3) % p              # M11: 3*X1*X2*(X1*Y2 + X2*Y1)
    Z3 = (Z3 * t4) % p              # M12: (Y1*Y2 + 3*b*Z1*Z2)(Y1*Z2 + Y2*Z1)
    Z3 = (Z3 + t0) % p              #      Z3

    return (X3, Y3, Z3)


def audit_rcb_add_ast():
    """Statically inspect rcb_add AST to certify zero conditional branches and exact 12M + 2m_{3b} ops."""
    src = inspect.getsource(rcb_add)
    tree = ast.parse(src)
    branch_nodes = tuple(
        cls for name in (
            "If", "IfExp", "For", "AsyncFor", "While",
            "Try", "TryStar", "With", "AsyncWith", "Match", "Assert",
            "BoolOp", "Compare",
        )
        for cls in (getattr(ast, name, None),)
        if cls is not None
    )
    branches = 0
    muls_general = 0
    muls_b3 = 0
    adds_subs = 0
    divs = 0
    for node in ast.walk(tree):
        if isinstance(node, branch_nodes):
            branches += 1
        elif isinstance(node, ast.BinOp):
            if isinstance(node.op, ast.Mult):
                left_is_b3 = isinstance(node.left, ast.Name) and node.left.id == "b3"
                right_is_b3 = isinstance(node.right, ast.Name) and node.right.id == "b3"
                if left_is_b3 or right_is_b3:
                    muls_b3 += 1
                else:
                    muls_general += 1
            elif isinstance(node.op, (ast.Add, ast.Sub)):
                adds_subs += 1
            elif isinstance(node.op, (ast.Div, ast.FloorDiv)):
                divs += 1
    return {
        "conditional_branches": branches,
        "general_muls": muls_general,
        "b3_muls": muls_b3,
        "adds_subs": adds_subs,
        "divisions": divs,
    }


# =============================================================================
# 2. Projective helpers, affine reference arithmetic, and deterministic PRNG
# =============================================================================

O_PROJ = (0, 1, 0)


def is_zero_triple(P, p):
    return (P[0] % p == 0) and (P[1] % p == 0) and (P[2] % p == 0)


def on_curve_proj(P, b, p):
    X, Y, Z = P
    if is_zero_triple(P, p):
        return False
    lhs = (Y * Y % p) * Z % p
    rhs = (pow(X, 3, p) + b * pow(Z, 3, p)) % p
    return lhs == rhs


def proj_eq(P, Q, p):
    """Exact projective equality P ~ Q in P^2(F_p) via cross products, rejecting (0,0,0)."""
    if is_zero_triple(P, p) or is_zero_triple(Q, p):
        return False
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    return (
        (X1 * Y2 - Y1 * X2) % p == 0
        and (X1 * Z2 - Z1 * X2) % p == 0
        and (Y1 * Z2 - Z1 * Y2) % p == 0
    )


def proj_neg(P, p):
    return (P[0] % p, (-P[1]) % p, P[2] % p)


def proj_phi(P, omega, p):
    return ((omega * P[0]) % p, P[1] % p, P[2] % p)


def proj_scale(P, s, p):
    assert s % p != 0
    return ((s * P[0]) % p, (s * P[1]) % p, (s * P[2]) % p)


def proj_to_aff(P, p):
    """Convert valid projective point to affine (x, y) or None for infinity."""
    assert not is_zero_triple(P, p), "Invalid (0,0,0) projective point!"
    X, Y, Z = P
    if Z % p == 0:
        assert X % p == 0 and Y % p != 0
        return None
    invZ = pow(Z, -1, p)
    return ((X * invZ) % p, (Y * invZ) % p)


def batch_proj_to_aff(pts, p):
    """Convert a list of finite projective points to affine using Montgomery's batch inversion."""
    n = len(pts)
    if n == 0:
        return []
    prods = [0] * n
    acc = 1
    for i, (_, _, Z) in enumerate(pts):
        assert Z % p != 0
        acc = (acc * Z) % p
        prods[i] = acc
    inv_acc = pow(acc, -1, p)
    res = [None] * n
    for i in range(n - 1, -1, -1):
        X, Y, Z = pts[i]
        prev = prods[i - 1] if i > 0 else 1
        invZ = (inv_acc * prev) % p
        inv_acc = (inv_acc * Z) % p
        res[i] = ((X * invZ) % p, (Y * invZ) % p)
    return res


def aff_add(P, Q, p):
    """Textbook reference affine addition on y^2 = x^3 + b (a = 0)."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def aff_phi(P, omega, p):
    if P is None:
        return None
    return ((omega * P[0]) % p, P[1])


def rcb_scalar_mul(k, P, b3, p):
    """Double-and-add scalar multiplication using ONLY branchless rcb_add for group ops."""
    R = O_PROJ
    A = P
    while k > 0:
        if k & 1:
            R = rcb_add(R, A, b3, p)
        A = rcb_add(A, A, b3, p)
        k >>= 1
    return R


def is_probable_prime(n):
    """Miller-Rabin primality check with 25 small prime bases."""
    if n < 2:
        return False
    small_primes = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    ]
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small_primes:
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


def det_uint256(seed_tag, idx):
    """Deterministic SHA-256-derived 256-bit unsigned integer."""
    h = hashlib.sha256(f"T-7589|{seed_tag}|{idx}".encode("ascii")).digest()
    return int.from_bytes(h, "big")


# =============================================================================
# 3. Inline canonical prime-order j = 0 curves: secp256k1, Pallas, Vesta
# =============================================================================

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G_SECP = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)
OMEGA_SECP = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAMBDA_SECP = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

P_PALLAS = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
P_VESTA = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001

OMEGA_PALLAS = 0x2D33357CB532458ED3552A23A8554E5005270D29D19FC7D27B7FD22F0201B547
LAMBDA_PALLAS = 0x397E65A7D7C1AD71AEE24B27E308F0A61259527EC1D4752E619D1840AF55F1B1

OMEGA_VESTA = 0x06819A58283E528E511DB4D81CF70F5A0FED467D47C033AF2AA9D2E050AA0E4F
LAMBDA_VESTA = 0x12CCCA834ACDBA712CAAD5DC57AAB1B01D1F8BD237AD31491DAD5EBDFDFE4AB9

CURVES = [
    {
        "name": "secp256k1",
        "p": P_SECP,
        "r": R_SECP,
        "b": 7,
        "G": G_SECP,
        "omega": OMEGA_SECP,
        "lam": LAMBDA_SECP,
    },
    {
        "name": "Pallas",
        "p": P_PALLAS,
        "r": P_VESTA,
        "b": 5,
        "G": (P_PALLAS - 1, 2),
        "omega": OMEGA_PALLAS,
        "lam": LAMBDA_PALLAS,
    },
    {
        "name": "Vesta",
        "p": P_VESTA,
        "r": P_PALLAS,
        "b": 5,
        "G": (P_VESTA - 1, 2),
        "omega": OMEGA_VESTA,
        "lam": LAMBDA_VESTA,
    },
]


# =============================================================================
# 4. Per-curve comprehensive verification suite
# =============================================================================

def verify_curve(curve, n_random=500):
    name = curve["name"]
    p = curve["p"]
    r = curve["r"]
    b = curve["b"]
    b3 = (3 * b) % p
    G_aff = curve["G"]
    G_proj = (G_aff[0], G_aff[1], 1)
    omega = curve["omega"]
    lam = curve["lam"]

    # (A) Curve parameter & completeness precondition checks
    assert is_probable_prime(p) and is_probable_prime(r)
    assert p % 3 == 1 and r % 3 == 1
    assert (4 * 0 + 27 * b * b) % p != 0
    # No rational 2-torsion <=> x^3 + b = 0 has no root in F_p <=> -b is a non-cube mod p
    neg_b_noncube = pow((-b) % p, (p - 1) // 3, p) != 1
    assert neg_b_noncube
    assert on_curve_proj(G_proj, b, p)
    # CM cube roots of unity
    assert omega != 1 and (omega * omega + omega + 1) % p == 0
    assert lam != 1 and (lam * lam + lam + 1) % r == 0
    # Generator order [r]G = O and CM eigenrelation phi(G) = [lambda]G via RCB
    rG = rcb_scalar_mul(r, G_proj, b3, p)
    assert not is_zero_triple(rG, p) and rG[0] == 0 and rG[2] == 0 and rG[1] != 0
    lamG = rcb_scalar_mul(lam, G_proj, b3, p)
    phiG = proj_phi(G_proj, omega, p)
    assert proj_eq(lamG, phiG, p)
    assert proj_to_aff(lamG, p) == aff_phi(G_aff, omega, p)

    # (B) Edge-case checks with ZERO special-case branches in rcb_add
    # Test on 4 distinct base points (G, [2]G, phi(G), random [k0]G), each with Z=1 AND randomized Z != 1
    twoG_proj = rcb_add(G_proj, G_proj, b3, p)
    k0 = 1 + (det_uint256(f"{name}|edge_k0", 0) % (r - 2))
    rand_edge_proj = rcb_scalar_mul(k0, G_proj, b3, p)
    base_pts_aff = [
        G_aff,
        proj_to_aff(twoG_proj, p),
        aff_phi(G_aff, omega, p),
        proj_to_aff(rand_edge_proj, p),
    ]

    edge_counts = {
        "O_plus_O": 0,
        "O_plus_P": 0,
        "P_plus_O": 0,
        "P_plus_negP": 0,
        "P_plus_P": 0,
        "P_plus_phiP": 0,
        "P_plus_phiP_plus_phi2P_eq_O": 0,
    }
    zero_triple_occurrences = 0

    # O + O for standard (0,1,0) and non-trivial (0, c1, 0) + (0, c2, 0)
    for idx_oo in range(4):
        c1 = 1 if idx_oo == 0 else (1 + det_uint256(f"{name}|oo_c1", idx_oo) % (p - 1))
        c2 = 1 if idx_oo == 0 else (1 + det_uint256(f"{name}|oo_c2", idx_oo) % (p - 1))
        res_oo = rcb_add((0, c1, 0), (0, c2, 0), b3, p)
        if is_zero_triple(res_oo, p):
            zero_triple_occurrences += 1
        assert res_oo == (0, pow(c1 * c2, 2, p), 0)
        assert proj_to_aff(res_oo, p) is None
        edge_counts["O_plus_O"] += 1

    for b_idx, P_aff in enumerate(base_pts_aff):
        for variant in range(2):
            if variant == 0:
                P = (P_aff[0], P_aff[1], 1)
                O_rep = O_PROJ
            else:
                s = 1 + (det_uint256(f"{name}|edge_s", b_idx * 2 + variant) % (p - 1))
                c = 1 + (det_uint256(f"{name}|edge_c", b_idx * 2 + variant) % (p - 1))
                P = proj_scale((P_aff[0], P_aff[1], 1), s, p)
                O_rep = (0, c, 0)

            # O + P
            r_op = rcb_add(O_rep, P, b3, p)
            if is_zero_triple(r_op, p):
                zero_triple_occurrences += 1
            assert on_curve_proj(r_op, b, p) and proj_eq(r_op, P, p)
            assert proj_to_aff(r_op, p) == P_aff
            if O_rep == O_PROJ:
                assert r_op == ((P[1] * P[0]) % p, (P[1] * P[1]) % p, (P[1] * P[2]) % p)
            edge_counts["O_plus_P"] += 1

            # P + O (and exact commutativity with O + P)
            r_po = rcb_add(P, O_rep, b3, p)
            if is_zero_triple(r_po, p):
                zero_triple_occurrences += 1
            assert r_po == r_op
            assert on_curve_proj(r_po, b, p) and proj_to_aff(r_po, p) == P_aff
            edge_counts["P_plus_O"] += 1

            # P + (-P)
            negP = proj_neg(P, p)
            r_inv = rcb_add(P, negP, b3, p)
            if is_zero_triple(r_inv, p):
                zero_triple_occurrences += 1
            assert r_inv[0] == 0 and r_inv[2] == 0 and r_inv[1] != 0
            assert on_curve_proj(r_inv, b, p) and proj_to_aff(r_inv, p) is None
            edge_counts["P_plus_negP"] += 1

            # P + P
            r_dbl = rcb_add(P, P, b3, p)
            if is_zero_triple(r_dbl, p):
                zero_triple_occurrences += 1
            assert on_curve_proj(r_dbl, b, p)
            assert proj_to_aff(r_dbl, p) == aff_add(P_aff, P_aff, p)
            edge_counts["P_plus_P"] += 1

            # P + phi(P) (also satisfies P + phi(P) = -phi^2(P) since phi^2 + phi + 1 = 0)
            phiP = proj_phi(P, omega, p)
            phiP_aff = aff_phi(P_aff, omega, p)
            r_pphi = rcb_add(P, phiP, b3, p)
            if is_zero_triple(r_pphi, p):
                zero_triple_occurrences += 1
            assert on_curve_proj(r_pphi, b, p)
            expected_pphi = aff_add(P_aff, phiP_aff, p)
            assert proj_to_aff(r_pphi, p) == expected_pphi
            phi2P = proj_phi(phiP, omega, p)
            assert proj_eq(r_pphi, proj_neg(phi2P, p), p)
            edge_counts["P_plus_phiP"] += 1

            # (P + phi(P)) + phi^2(P) = O
            r_char = rcb_add(r_pphi, phi2P, b3, p)
            if is_zero_triple(r_char, p):
                zero_triple_occurrences += 1
            assert r_char[0] == 0 and r_char[2] == 0 and r_char[1] != 0
            edge_counts["P_plus_phiP_plus_phi2P_eq_O"] += 1

    # (C) Generate 3 * n_random = 1500 genuinely independent full-range 256-bit random
    # curve points [k_i]G via 6-bit fixed-base windowed RCB scalar multiplication,
    # then randomize every point's projective Z coordinate by an independent s_i in F_p*.
    W = 6
    MASK = (1 << W) - 1
    n_win = (r.bit_length() + W - 1) // W
    fb_tables = []
    base = G_proj
    for _ in range(n_win):
        tbl = [O_PROJ] * (1 << W)
        cur = base
        for j in range(1, 1 << W):
            tbl[j] = cur
            cur = rcb_add(cur, base, b3, p)
        fb_tables.append(tbl)
        base = cur  # [2^W] * base

    def fixed_base_mul(k):
        acc = O_PROJ
        tmp = k % r
        for w in range(n_win):
            acc = rcb_add(acc, fb_tables[w][tmp & MASK], b3, p)
            tmp >>= W
        return acc

    # Sanity-check fixed_base_mul against binary rcb_scalar_mul on a full 256-bit scalar
    k_check = 1 + (det_uint256(f"{name}|fb_check", 0) % (r - 1))
    assert proj_eq(fixed_base_mul(k_check), rcb_scalar_mul(k_check, G_proj, b3, p), p)

    total_pts = 3 * n_random
    scalars = []
    proj_pts = []
    for i in range(total_pts):
        ki = 1 + (det_uint256(f"{name}|rand_scalar", i) % (r - 1))
        scalars.append(ki)
        pt = fixed_base_mul(ki)
        assert not is_zero_triple(pt, p) and pt[2] != 0
        s = 1 + (det_uint256(f"{name}|pt_scale", i) % (p - 1))
        proj_pts.append(proj_scale(pt, s, p))

    # Batch-convert all 3 * n_random points to affine via Montgomery's trick
    aff_pts = batch_proj_to_aff(proj_pts, p)

    # Run all 500 random trials per curve:
    #   1) P + Q projective vs affine AND vs exact scalar homomorphism [(k_P + k_Q) mod r]G
    #   2) Commutativity: rcb_add(P, Q) == rcb_add(Q, P) exactly coordinatewise
    #   3) Associativity: (P + Q) + R ~ P + (Q + R) AND matches affine
    #   4) CM equivariance: rcb_add(phi(P), phi(Q)) == phi(rcb_add(P, Q)) exactly coordinatewise
    add_ok = 0
    scalar_hom_ok = 0
    comm_exact_ok = 0
    assoc_proj_ok = 0
    assoc_aff_ok = 0
    cm_exact_ok = 0
    cm_aff_ok = 0

    pq_proj_list = []
    pqr_l_list = []
    pqr_r_list = []
    cm_lhs_list = []

    for i in range(n_random):
        P = proj_pts[3 * i]
        Q = proj_pts[3 * i + 1]
        R = proj_pts[3 * i + 2]

        PQ = rcb_add(P, Q, b3, p)
        QP = rcb_add(Q, P, b3, p)
        if is_zero_triple(PQ, p):
            zero_triple_occurrences += 1
        assert on_curve_proj(PQ, b, p)
        if PQ == QP:
            comm_exact_ok += 1

        # Exact scalar homomorphism check: [k_P + k_Q mod r]G ~ P + Q
        k_sum = (scalars[3 * i] + scalars[3 * i + 1]) % r
        expected_sum_proj = fixed_base_mul(k_sum)
        if proj_eq(PQ, expected_sum_proj, p):
            scalar_hom_ok += 1

        # Associativity
        QR = rcb_add(Q, R, b3, p)
        lhs_assoc = rcb_add(PQ, R, b3, p)
        rhs_assoc = rcb_add(P, QR, b3, p)
        if is_zero_triple(lhs_assoc, p) or is_zero_triple(rhs_assoc, p):
            zero_triple_occurrences += 1
        assert on_curve_proj(lhs_assoc, b, p) and on_curve_proj(rhs_assoc, b, p)
        if proj_eq(lhs_assoc, rhs_assoc, p):
            assoc_proj_ok += 1

        # CM omega-equivariance
        phiP = proj_phi(P, omega, p)
        phiQ = proj_phi(Q, omega, p)
        lhs_cm = rcb_add(phiP, phiQ, b3, p)
        rhs_cm = proj_phi(PQ, omega, p)
        if is_zero_triple(lhs_cm, p):
            zero_triple_occurrences += 1
        assert on_curve_proj(lhs_cm, b, p)
        if lhs_cm == rhs_cm:
            cm_exact_ok += 1

        pq_proj_list.append(PQ)
        pqr_l_list.append(lhs_assoc)
        pqr_r_list.append(rhs_assoc)
        cm_lhs_list.append(lhs_cm)

    # Verify exact affine agreement for all 500 P+Q, 500 (P+Q)+R, and 500 phi(P)+phi(Q)
    # Using Montgomery batch inversion for finite points (fallback handled if Z==0)
    def convert_any(pts_list):
        finite_idx = [i for i, pt in enumerate(pts_list) if pt[2] != 0]
        finite_aff = batch_proj_to_aff([pts_list[i] for i in finite_idx], p)
        out = [None] * len(pts_list)
        for i, pt in enumerate(pts_list):
            if pt[2] == 0:
                assert pt[0] == 0 and pt[1] != 0
                out[i] = None
        for idx, aff in zip(finite_idx, finite_aff):
            out[idx] = aff
        return out

    pq_aff_rcb = convert_any(pq_proj_list)
    pqr_l_aff = convert_any(pqr_l_list)
    pqr_r_aff = convert_any(pqr_r_list)
    cm_lhs_aff = convert_any(cm_lhs_list)

    for i in range(n_random):
        P_a = aff_pts[3 * i]
        Q_a = aff_pts[3 * i + 1]
        R_a = aff_pts[3 * i + 2]

        PQ_a = aff_add(P_a, Q_a, p)
        if pq_aff_rcb[i] == PQ_a:
            add_ok += 1

        PQR_a = aff_add(PQ_a, R_a, p)
        if pqr_l_aff[i] == PQR_a and pqr_r_aff[i] == PQR_a:
            assoc_aff_ok += 1

        phi_PQ_a = aff_phi(PQ_a, omega, p)
        if cm_lhs_aff[i] == phi_PQ_a:
            cm_aff_ok += 1

    assert add_ok == n_random
    assert scalar_hom_ok == n_random
    assert comm_exact_ok == n_random
    assert assoc_proj_ok == n_random and assoc_aff_ok == n_random
    assert cm_exact_ok == n_random and cm_aff_ok == n_random
    assert zero_triple_occurrences == 0

    return {
        "curve": name,
        "b": b,
        "p_bits": p.bit_length(),
        "r_bits": r.bit_length(),
        "p_mod_3": p % 3,
        "neg_b_is_noncube": neg_b_noncube,
        "generator_order_ok": True,
        "cm_eigenrelation_ok": True,
        "edge_cases": edge_counts,
        "edge_cases_total": sum(edge_counts.values()),
        "random_pairs": n_random,
        "random_add_affine_match": add_ok,
        "random_scalar_hom_match": scalar_hom_ok,
        "random_comm_exact_match": comm_exact_ok,
        "random_assoc_proj_match": assoc_proj_ok,
        "random_assoc_affine_match": assoc_aff_ok,
        "random_cm_exact_match": cm_exact_ok,
        "random_cm_affine_match": cm_aff_ok,
        "zero_triple_occurrences": zero_triple_occurrences,
    }


def main():
    t_start = time.perf_counter()
    ast_audit = audit_rcb_add_ast()
    assert ast_audit["conditional_branches"] == 0
    assert ast_audit["general_muls"] == 12
    assert ast_audit["b3_muls"] == 2
    assert ast_audit["divisions"] == 0

    per_curve = {}
    for curve in CURVES:
        res = verify_curve(curve, n_random=500)
        per_curve[curve["name"]] = res

    elapsed_s = round(time.perf_counter() - t_start, 4)
    assert elapsed_s < 30.0

    summary = {
        "ok": True,
        "algorithm": "Renes-Costello-Batina Algorithm 7 (a = 0, 12M + 2m_{3b})",
        "ast_audit": ast_audit,
        "curves_verified": ["secp256k1", "Pallas", "Vesta"],
        "total_edge_checks": sum(v["edge_cases_total"] for v in per_curve.values()),
        "total_random_additions": sum(v["random_add_affine_match"] for v in per_curve.values()),
        "total_random_scalar_homomorphism": sum(v["random_scalar_hom_match"] for v in per_curve.values()),
        "total_random_associativity": sum(v["random_assoc_affine_match"] for v in per_curve.values()),
        "total_random_cm_equivariance": sum(v["random_cm_exact_match"] for v in per_curve.values()),
        "total_zero_triple_occurrences": sum(v["zero_triple_occurrences"] for v in per_curve.values()),
        "per_curve": per_curve,
    }

    print(f"Verified RCB Algorithm 7 across 3 curves in {elapsed_s}s.")
    print("ECDLP_RESULT_JSON: " + json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Standalone pure-stdlib verifier for T-8221 (ECDLP.R359.H2):
Verifies Brier-Joye x-only differential addition sum & product identities and
executes a full pure x-only projective XZ Brier-Joye Montgomery ladder on
NIST P-256 (FIPS 186-4):
  1. Certifies NIST P-256 inline (unreduced [r]G = O and [r - 1]G = -G);
  2. Verifies H2 (N_+ + N_- and N_+ * N_-) plus both affine sum and product
     differential addition formulas across 50 deterministic point pairs;
  3. Runs a pure x-only projective XZ Brier-Joye Montgomery ladder (using ONLY
     x(G), zero y-coordinates inside the ladder) on 30 random 256-bit scalars
     plus 4 boundary scalars {2, 3, r-2, r-1}, verifying exact match against
     full affine scalar multiplication [k]G.
"""

import hashlib
import json

# NIST P-256 (FIPS 186-4)
P = 0xFFFFFFFF00000001000000000000000000000000FFFFFFFFFFFFFFFFFFFFFFFF
A = (P - 3) % P
B = 0x5AC635D8AA3A93E7B3EBBD55769886BC651D06B0CC53B0F63BCE3C3E27D2604B
R = 0xFFFFFFFF00000000FFFFFFFFFFFFFFFFBCE6FAADA7179E84F3B9CAC2FC632551
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)

NUM_PAIRS = 50
NUM_LADDERS = 30


def on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + A) * pow(2 * y1, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    assert k >= 0
    acc = None
    cur = pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return acc


def bj_xdbl(X: int, Z: int):
    """Projective XZ Brier-Joye doubling (zero inversions)."""
    X2 = (X * X) % P
    Z2 = (Z * Z) % P
    Z3 = (Z2 * Z) % P
    X_out = (pow((X2 - A * Z2) % P, 2, P) - 8 * B * X * Z3) % P
    Z_out = (4 * Z * ((X2 * X + A * X * Z2 + B * Z3) % P)) % P
    return X_out, Z_out


def bj_xadd_sum(X1: int, Z1: int, X2: int, Z2: int, X0: int, Z0: int):
    """Projective XZ Brier-Joye differential addition (sum form, zero inversions)."""
    X1Z2 = (X1 * Z2) % P
    X2Z1 = (X2 * Z1) % P
    Z1Z2 = (Z1 * Z2) % P
    X1X2 = (X1 * X2) % P
    D = pow((X2Z1 - X1Z2) % P, 2, P)
    num_sum = (2 * ((X1Z2 + X2Z1) % P) * ((X1X2 + A * Z1Z2) % P) + 4 * B * Z1Z2 * Z1Z2) % P
    X3 = (Z0 * num_sum - X0 * D) % P
    Z3 = (Z0 * D) % P
    return X3, Z3


def bj_ladder_x_only(k: int, xG: int) -> int:
    """
    Pure x-only Brier-Joye Montgomery ladder computing x([k]G) for k >= 1
    using ONLY x(G) (zero y-coordinates).
    Invariant before processing each bit below the MSB:
      R0 = [m]G, R1 = [m + 1]G, with R1 - R0 = G = (xG : 1).
    """
    assert k >= 1
    if k == 1:
        return xG
    X0, Z0 = xG, 1
    X1, Z1 = bj_xdbl(X0, Z0)  # R0 = G, R1 = 2G
    bits = bin(k)[3:]  # bits strictly below the MSB (which is 1)
    for bit in bits:
        if bit == "0":
            # (R0, R1) -> (2*R0, R0 + R1)
            X1, Z1 = bj_xadd_sum(X0, Z0, X1, Z1, xG, 1)
            X0, Z0 = bj_xdbl(X0, Z0)
        else:
            # (R0, R1) -> (R0 + R1, 2*R1)
            X0, Z0 = bj_xadd_sum(X0, Z0, X1, Z1, xG, 1)
            X1, Z1 = bj_xdbl(X1, Z1)
    assert Z0 != 0
    return (X0 * pow(Z0, -1, P)) % P


def det_scalar(label: str) -> int:
    h = hashlib.sha256(label.encode("ascii")).digest()
    return 2 + (int.from_bytes(h, "big") % (R - 3))


def main():
    violations = 0
    g_on = on_curve(G)
    negG = (G[0], (-G[1]) % P)
    rG_O = ec_mul_unreduced(R, G) is None
    rm1G_negG = ec_mul_unreduced(R - 1, G) == negG
    if not (g_on and rG_O and rm1G_negG):
        violations += 1

    # 1. Verify H2 sum/product identities + affine/projective diff-add on 50 point pairs
    h2_sum_ok = 0
    h2_prod_ok = 0
    affine_sum_prod_ok = 0
    for i in range(NUM_PAIRS):
        k1 = det_scalar(f"T-8221:pair1:{i}")
        k2 = det_scalar(f"T-8221:pair2:{i}")
        P1 = ec_mul_unreduced(k1, G)
        P2 = ec_mul_unreduced(k2, G)
        assert P1 is not None and P2 is not None and P1[0] != P2[0]
        x1, y1 = P1
        x2, y2 = P2
        dx = (x2 - x1) % P
        dx2 = (dx * dx) % P

        Nplus = (pow((y2 - y1) % P, 2, P) - (x1 + x2) * dx2) % P
        Nminus = (pow((y2 + y1) % P, 2, P) - (x1 + x2) * dx2) % P
        rhs_sum = (2 * (x1 + x2) * (x1 * x2 + A) + 4 * B) % P
        rhs_prod = (dx2 * (pow((x1 * x2 - A) % P, 2, P) - 4 * B * (x1 + x2))) % P

        if (Nplus + Nminus) % P == rhs_sum:
            h2_sum_ok += 1
        else:
            violations += 1
        if (Nplus * Nminus) % P == rhs_prod:
            h2_prod_ok += 1
        else:
            violations += 1

        P_plus = ec_add(P1, P2)
        P_minus = ec_add(P1, (x2, (-y2) % P))
        assert P_plus is not None and P_minus is not None
        inv_dx2 = pow(dx2, -1, P)
        if (
            (P_plus[0] + P_minus[0]) % P == (rhs_sum * inv_dx2) % P
            and (P_plus[0] * P_minus[0]) % P
            == ((pow((x1 * x2 - A) % P, 2, P) - 4 * B * (x1 + x2)) * inv_dx2) % P
        ):
            affine_sum_prod_ok += 1
        else:
            violations += 1

    # 2. Verify 30 random 256-bit full x-only Brier-Joye Montgomery ladders on NIST P-256
    ladders_ok = 0
    for i in range(NUM_LADDERS):
        k = det_scalar(f"T-8221:ladder:{i}")
        # Ensure genuine full-width 256-bit scalar (set bit 254 if smaller, stay < R)
        if k.bit_length() < 250:
            k |= 1 << 254
        assert 2 <= k <= R - 2
        x_bj = bj_ladder_x_only(k, G[0])
        Q_aff = ec_mul_unreduced(k, G)
        assert Q_aff is not None
        if x_bj == Q_aff[0]:
            ladders_ok += 1
        else:
            violations += 1

    # 3. Verify 4 boundary scalars {2, 3, R-2, R-1}
    boundaries_ok = 0
    for kb in (2, 3, R - 2, R - 1):
        x_bj = bj_ladder_x_only(kb, G[0])
        Q_aff = ec_mul_unreduced(kb, G)
        if Q_aff is not None and x_bj == Q_aff[0]:
            boundaries_ok += 1
        else:
            violations += 1

    result = {
        "affine_sum_prod_ok": affine_sum_prod_ok,
        "basepoint_on_curve": g_on,
        "boundary_ladders_ok": boundaries_ok,
        "curve": "NIST P-256",
        "h2_prod_identities_ok": h2_prod_ok,
        "h2_sum_identities_ok": h2_sum_ok,
        "ladders_256bit_ok": ladders_ok,
        "ladders_tested": NUM_LADDERS,
        "pairs_tested": NUM_PAIRS,
        "task_id": "T-8221",
        "theorem": "ECDLP.R359.H2",
        "unreduced_rG_eq_O": rG_O,
        "unreduced_rm1G_eq_negG": rm1G_negG,
        "violations": violations,
    }
    assert violations == 0, f"Violations: {result}"
    print("ECDLP_RESULT_JSON:", json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

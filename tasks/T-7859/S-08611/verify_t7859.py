#!/usr/bin/env python3
"""Pure-stdlib deterministic benchmark for T-7859 (J0-GLV-Straus.2 / R904).

Self-contained Solinas Joint Sparse Form (JSF) + 2D GLV-Straus simultaneous
scalar multiplication benchmark on secp256k1 (all parameters inline):
- Certifies beta^2 + beta + 1 = 0 mod p, lambda^2 + lambda + 1 = 0 mod r,
  [r]G = O, and phi(G) = (beta*Gx, Gy) = [lambda]G.
- Computes the reduced 2D GLV lattice basis via extended Euclidean algorithm
  and decomposes 50 deterministic 256-bit scalars k = k1 + lambda*k2 (mod r)
  via Babai rounding.
- Computes Solinas JSF of (|k1|, |k2|), verifies exact reconstruction, JSF-1
  (at least one zero column in every 3 consecutive columns), and JSF-2
  (adjacent nonzero digits in a row match sign and are paired with a zero/nonzero
  transition in the other row), measuring mean joint Hamming density (~0.50).
- Compares 2D GLV-JSF-Straus against standard 256-bit NAF double-and-add on
  all 50 scalars, verifying 50/50 exact affine curve-point equality and
  reporting exact mean doubling and addition counts.

Note: Constant-factor scalar-multiplication speedup only; makes no o(sqrt(r))
ECDLP complexity or security claim. Emits flat timing-free ECDLP_RESULT_JSON.
"""
import json

# --- Inline secp256k1 parameters ---
P = (1 << 256) - (1 << 32) - 977
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
# Standard secp256k1 GLV cube root of unity beta mod P and eigenvalue lambda mod R
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAMBDA = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


# --- Fast Jacobian projective arithmetic on y^2 = x^3 + 7 (a = 0) ---
def jac_dbl(Q):
    if Q is None:
        return None
    X1, Y1, Z1 = Q
    if Y1 == 0 or Z1 == 0:
        return None
    A = (X1 * X1) % P
    B = (Y1 * Y1) % P
    C = (B * B) % P
    t = (X1 + B) % P
    D = (2 * ((t * t - A - C) % P)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add_mixed(Q, P_aff):
    """Mixed Jacobian + affine addition (P_aff = (x2, y2))."""
    if P_aff is None:
        return Q
    if Q is None:
        return (P_aff[0], P_aff[1], 1)
    X1, Y1, Z1 = Q
    x2, y2 = P_aff
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(Q)
        return None
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    if Q is None:
        return None
    X, Y, Z = Q
    if Z == 0:
        return None
    invZ = pow(Z, -1, P)
    invZ2 = (invZ * invZ) % P
    invZ3 = (invZ2 * invZ) % P
    return ((X * invZ2) % P, (Y * invZ3) % P)


def aff_neg(Q):
    return None if Q is None else (Q[0], (-Q[1]) % P)


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_binary(k: int, base):
    """Reference binary double-and-add for independent verification."""
    acc = None
    for bit in bin(k)[2:]:
        acc = jac_dbl(acc)
        if bit == "1":
            acc = jac_add_mixed(acc, base)
    return jac_to_aff(acc)


# --- Standard NAF encoding & NAF double-and-add ---
def naf_encode(k: int):
    """MSB-first Non-Adjacent Form (digits in {-1, 0, 1}, no adjacent nonzeros)."""
    digits = []
    n = k
    while n > 0:
        if n & 1:
            di = 2 - (n & 3)
            n -= di
        else:
            di = 0
        digits.append(di)
        n >>= 1
    digits.reverse()
    return digits


def ec_mul_naf(k: int, base):
    """256-bit NAF double-and-add counting exact doublings and additions."""
    digits = naf_encode(k)
    neg_base = aff_neg(base)
    acc = None
    dbls = 0
    adds = 0
    started = False
    for d in digits:
        if started:
            acc = jac_dbl(acc)
            dbls += 1
        if d == 1:
            if not started:
                acc = (base[0], base[1], 1)
                started = True
            else:
                acc = jac_add_mixed(acc, base)
                adds += 1
        elif d == -1:
            if not started:
                acc = (neg_base[0], neg_base[1], 1)
                started = True
            else:
                acc = jac_add_mixed(acc, neg_base)
                adds += 1
    return jac_to_aff(acc), dbls, adds, digits


# --- GLV lattice basis (extended Euclidean algorithm) + Babai rounding ---
def compute_glv_basis(r: int, lam: int):
    """Compute short GLV basis (a1, b1), (a2, b2) with a_i + b_i*lam = 0 mod r."""
    sqrt_r = 1
    while (sqrt_r + 1) * (sqrt_r + 1) <= r:
        sqrt_r <<= 1
    # Exact isqrt
    import math
    s = math.isqrt(r)
    r0, r1 = r, lam
    t0, t1 = 0, 1
    while r1 >= s:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    # v1 = (r1, -t1)
    a1, b1 = r1, -t1
    # Next step (r2, -t2) vs previous (r0, -t0): pick shorter
    q = r0 // r1
    r2 = r0 - q * r1
    t2 = t0 - q * t1
    if r0 * r0 + t0 * t0 <= r2 * r2 + t2 * t2:
        a2, b2 = r0, -t0
    else:
        a2, b2 = r2, -t2
    # Ensure exact lattice congruences a_i + b_i*lam = 0 mod r
    assert (a1 + b1 * lam) % r == 0
    assert (a2 + b2 * lam) % r == 0
    return (a1, b1), (a2, b2)


def round_div(num: int, den: int) -> int:
    """Exact nearest-integer division (ties rounded away from zero)."""
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((-2 * num + den) // (2 * den))


def glv_decompose(k: int, r: int, basis):
    """Babai rounding decomposition k = k1 + k2 * lambda (mod r)."""
    (a1, b1), (a2, b2) = basis
    det = a1 * b2 - b1 * a2
    # Solve c1 * v1 + c2 * v2 ≈ (k, 0) => c1 = round(b2 * k / det), c2 = round(-b1 * k / det)
    c1 = round_div(b2 * k, det)
    c2 = round_div(-b1 * k, det)
    k1 = k - c1 * a1 - c2 * a2
    k2 = -c1 * b1 - c2 * b2
    return k1, k2


# --- Solinas Joint Sparse Form (JSF) ---
def solinas_jsf_nonneg(k0: int, k1: int):
    """Compute Solinas JSF of non-negative integers (k0, k1).
    Returns MSB-first list of column pairs (u0, u1) in {-1, 0, 1}^2."""
    d0, d1 = 0, 0
    lsb = []
    while k0 + d0 > 0 or k1 + d1 > 0:
        l0 = k0 + d0
        l1 = k1 + d1
        if l0 % 2 == 0:
            u0 = 0
        else:
            u0 = 2 - (l0 % 4)
            if (l0 % 8 in (3, 5)) and (l1 % 4 == 2):
                u0 = -u0
        if l1 % 2 == 0:
            u1 = 0
        else:
            u1 = 2 - (l1 % 4)
            if (l1 % 8 in (3, 5)) and (l0 % 4 == 2):
                u1 = -u1
        lsb.append((u0, u1))
        if 2 * d0 == 1 + u0:
            d0 = 1 - d0
        if 2 * d1 == 1 + u1:
            d1 = 1 - d1
        k0 //= 2
        k1 //= 2
    lsb.reverse()
    return lsb


def check_jsf_invariants(cols, k0: int, k1: int) -> bool:
    """Check exact reconstruction, JSF-1 (zero col in every 3 consecutive), and JSF-2."""
    # Exact reconstruction
    v0, v1 = 0, 0
    for u0, u1 in cols:
        if u0 not in (-1, 0, 1) or u1 not in (-1, 0, 1):
            return False
        v0 = 2 * v0 + u0
        v1 = 2 * v1 + u1
    if (v0, v1) != (k0, k1):
        return False
    # JSF-1: every 3 consecutive columns contain at least one (0, 0) column
    for i in range(len(cols) - 2):
        if not any(cols[i + j] == (0, 0) for j in range(3)):
            return False
    # JSF-2 (in LSB order): adjacent nonzero terms in one row have the same sign,
    # and the other row has 0 at the lower position and nonzero at the higher position.
    lsb = list(reversed(cols))
    for i in range(len(lsb) - 1):
        for row in (0, 1):
            other = 1 - row
            if lsb[i][row] != 0 and lsb[i + 1][row] != 0:
                if lsb[i][row] != lsb[i + 1][row]:
                    return False
                if lsb[i][other] != 0 or lsb[i + 1][other] == 0:
                    return False
    return True


def ec_mul_glv_jsf_straus(k: int, base, phi_base, basis):
    """2D GLV-JSF-Straus simultaneous scalar multiplication with exact op counts."""
    k1, k2 = glv_decompose(k, R, basis)
    P1 = aff_neg(base) if k1 < 0 else base
    P2 = aff_neg(phi_base) if k2 < 0 else phi_base
    ak1, ak2 = abs(k1), abs(k2)
    cols = solinas_jsf_nonneg(ak1, ak2)
    jsf_ok = check_jsf_invariants(cols, ak1, ak2)

    # Precomputation table: P1 + P2 and P1 - P2 (2 affine additions; negations are free)
    P1_plus_P2 = aff_add(P1, P2)
    P1_minus_P2 = aff_add(P1, aff_neg(P2))
    table = {
        (0, 0): None,
        (1, 0): P1,
        (-1, 0): aff_neg(P1),
        (0, 1): P2,
        (0, -1): aff_neg(P2),
        (1, 1): P1_plus_P2,
        (-1, -1): aff_neg(P1_plus_P2),
        (1, -1): P1_minus_P2,
        (-1, 1): aff_neg(P1_minus_P2),
    }

    acc = None
    dbls = 0
    adds = 2  # precomputing P1+P2 and P1-P2
    started = False
    for col in cols:
        if started:
            acc = jac_dbl(acc)
            dbls += 1
        inc = table[col]
        if inc is not None:
            if not started:
                acc = (inc[0], inc[1], 1)
                started = True
            else:
                acc = jac_add_mixed(acc, inc)
                adds += 1
    return jac_to_aff(acc), dbls, adds, cols, k1, k2, jsf_ok


def main():
    violations = 0

    # 1. Certify secp256k1 inline parameters & GLV endomorphism
    if (GY * GY - (GX * GX * GX + 7)) % P != 0:
        violations += 1
    if (BETA * BETA + BETA + 1) % P != 0 or BETA == 1:
        violations += 1
    if (LAMBDA * LAMBDA + LAMBDA + 1) % R != 0 or LAMBDA == 1:
        violations += 1
    if ec_mul_binary(R, G) is not None:
        violations += 1
    phiG = ((BETA * GX) % P, GY)
    if ec_mul_binary(LAMBDA, G) != phiG:
        violations += 1

    basis = compute_glv_basis(R, LAMBDA)

    # 2. Generate 50 deterministic 256-bit scalars k in [1, R - 1]
    n_scalars = 50
    scalars = []
    state = 0x243F6A8885A308D313198A2E03707344A4093822299F31D0082EFA98EC4E6C89
    mul_c = 0x5851F42D4C957F2D14057B7EF767814F
    inc_c = 0x1442695040888963407
    mask256 = (1 << 256) - 1
    for _ in range(n_scalars):
        state = (state * mul_c + inc_c) & mask256
        k = (state % (R - 1)) + 1
        scalars.append(k)

    exact_matches = 0
    jsf_invariants_ok = 0
    total_jsf_cols = 0
    total_jsf_nz = 0
    total_glv_dbls = 0
    total_glv_adds = 0
    total_naf_dbls = 0
    total_naf_adds = 0
    max_half_bits = 0

    for k in scalars:
        pt_glv, g_dbls, g_adds, cols, k1, k2, jsf_ok = ec_mul_glv_jsf_straus(k, G, phiG, basis)
        pt_naf, n_dbls, n_adds, naf_digits = ec_mul_naf(k, G)

        if (k1 + k2 * LAMBDA - k) % R != 0:
            violations += 1
        if not jsf_ok:
            violations += 1
        else:
            jsf_invariants_ok += 1
        if pt_glv != pt_naf:
            violations += 1
        else:
            exact_matches += 1

        max_half_bits = max(max_half_bits, abs(k1).bit_length(), abs(k2).bit_length())
        total_jsf_cols += len(cols)
        total_jsf_nz += sum(1 for c in cols if c != (0, 0))
        total_glv_dbls += g_dbls
        total_glv_adds += g_adds
        total_naf_dbls += n_dbls
        total_naf_adds += n_adds

    mean_jsf_density = round(total_jsf_nz / total_jsf_cols, 4)
    mean_jsf_len = round(total_jsf_cols / n_scalars, 2)
    mean_glv_dbls = round(total_glv_dbls / n_scalars, 2)
    mean_glv_adds = round(total_glv_adds / n_scalars, 2)
    mean_naf_dbls = round(total_naf_dbls / n_scalars, 2)
    mean_naf_adds = round(total_naf_adds / n_scalars, 2)
    doubling_reduction_ratio = round(total_naf_dbls / total_glv_dbls, 4)
    total_op_reduction_ratio = round(
        (total_naf_dbls + total_naf_adds) / (total_glv_dbls + total_glv_adds), 4
    )

    out = {
        "ok": violations == 0 and exact_matches == n_scalars and jsf_invariants_ok == n_scalars,
        "violations": violations,
        "scalars_tested": n_scalars,
        "exact_point_matches": exact_matches,
        "jsf_invariants_passed": jsf_invariants_ok,
        "max_half_scalar_bits": max_half_bits,
        "mean_jsf_length": mean_jsf_len,
        "mean_jsf_joint_density": mean_jsf_density,
        "mean_glv_straus_doublings": mean_glv_dbls,
        "mean_glv_straus_additions": mean_glv_adds,
        "mean_naf_doublings": mean_naf_dbls,
        "mean_naf_additions": mean_naf_adds,
        "doubling_reduction_ratio": doubling_reduction_ratio,
        "total_group_op_reduction_ratio": total_op_reduction_ratio,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7859 secp256k1 GLV-JSF-Straus benchmark: {exact_matches}/{n_scalars} matches, "
        f"JSF density={mean_jsf_density}, dbls={mean_glv_dbls} vs {mean_naf_dbls} "
        f"({doubling_reduction_ratio}x), adds={mean_glv_adds} vs {mean_naf_adds}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

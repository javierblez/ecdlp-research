#!/usr/bin/env python3
"""
T-8509 Verifier: Joint Shamir's Trick + 2D GLV Scalar Multiplication on secp256k1
(pure Python stdlib, deterministic, all parameters inline).

Checks:
  1. Exact inline secp256k1 parameters (p, a=0, b=7, n, G, beta, lambda):
     certifies G on curve, unreduced [n]G == O, [n-1]G == -G,
     beta^2 + beta + 1 == 0 (mod p), lambda^2 + lambda + 1 == 0 (mod n),
     and phi(G) = (beta*Gx mod p, Gy) == [lambda]G.
  2. Gauss-reduced 2D GLV lattice basis (v1, v2) of ker((x,y) -> x + y*lambda mod n)
     derived inline, plus exact Babai nearest-plane decomposition k = k1 + k2*lambda (mod n).
  3. Across N_TRIALS = 200 deterministic 256-bit scalars k in [1, n-1] (plus 6 edge cases):
       - k1 + k2*lambda == k (mod n) on 100%,
       - max(|k1|, |k2|) < 2^128 on 100%,
       - [k]_{GLV+Shamir} G == [k]_{bin} G identically on 100%,
       - glv_dbls <= 128 on 100%,
       - mean doubling reduction >= 50% and mean total-op reduction >= 35%.
"""

import hashlib
import json

# Exact secp256k1 domain and GLV CM endomorphism parameters (SEC 2 v2 / Gallant-Lambert-Vanstone)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0
B = 7
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)

BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAMBDA = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

N_TRIALS = 200
SEED_TAG = b"T-8509-secp256k1-glv-shamir-v1"


def is_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def affine_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def phi_map(pt):
    if pt is None:
        return None
    return ((BETA * pt[0]) % P, pt[1])


def jac_to_affine(pt):
    if pt is None:
        return None
    x, y, z = pt
    if z == 0:
        return None
    z_inv = pow(z, P - 2, P)
    z2 = (z_inv * z_inv) % P
    z3 = (z2 * z_inv) % P
    return ((x * z2) % P, (y * z3) % P)


def jac_double(pt):
    """Exact Jacobian doubling for y^2 = x^3 + 7 (a = 0)."""
    if pt is None:
        return None
    x1, y1, z1 = pt
    if y1 == 0 or z1 == 0:
        return None
    y1_sq = (y1 * y1) % P
    s = (4 * x1 * y1_sq) % P
    m = (3 * x1 * x1) % P
    x3 = (m * m - 2 * s) % P
    y1_4 = (y1_sq * y1_sq) % P
    y3 = (m * (s - x3) - 8 * y1_4) % P
    z3 = (2 * y1 * z1) % P
    return (x3, y3, z3)


def jac_add_affine(pt, q_aff):
    """Exact mixed Jacobian + affine addition on y^2 = x^3 + 7."""
    if q_aff is None:
        return pt
    x2, y2 = q_aff
    if pt is None:
        return (x2, y2, 1)
    x1, y1, z1 = pt
    if z1 == 0:
        return (x2, y2, 1)
    z1z1 = (z1 * z1) % P
    u2 = (x2 * z1z1) % P
    s2 = (y2 * z1 % P) * z1z1 % P
    h = (u2 - x1) % P
    r = (s2 - y1) % P
    if h == 0:
        if r == 0:
            return jac_double(pt)
        return None
    hh = (h * h) % P
    hhh = (h * hh) % P
    v = (x1 * hh) % P
    x3 = (r * r - hhh - 2 * v) % P
    y3 = (r * (v - x3) - y1 * hhh) % P
    z3 = (z1 * h) % P
    return (x3, y3, z3)


def scalar_mul_binary(k, base_aff):
    """
    Unreduced MSB-first binary double-and-add (Jacobian-affine).
    Never reduces k mod N. Returns (affine_point, adds, dbls).
    """
    if k == 0 or base_aff is None:
        return None, 0, 0
    if k < 0:
        k = -k
        base_aff = affine_neg(base_aff)
    bits = k.bit_length()
    acc = (base_aff[0], base_aff[1], 1)
    adds = 0
    dbls = 0
    for i in range(bits - 2, -1, -1):
        acc = jac_double(acc)
        dbls += 1
        if (k >> i) & 1:
            acc = jac_add_affine(acc, base_aff)
            adds += 1
    return jac_to_affine(acc), adds, dbls


def round_div(num, den):
    """Exact nearest-integer division (rounds half away from zero) for den > 0."""
    if den < 0:
        num, den = -num, -den
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((-2 * num + den) // (2 * den))


def gauss_reduce_glv(n_ord, lam):
    """
    Exact Gauss 2D lattice reduction on L = span{(n, 0), (-lam, 1)} = ker(x + y*lam = 0 mod n).
    Returns reduced basis (v1, v2) with det(v1, v2) = +n.
    """
    u = (n_ord, 0)
    v = (-lam, 1)
    while True:
        nu = u[0] * u[0] + u[1] * u[1]
        nv = v[0] * v[0] + v[1] * v[1]
        if nv < nu:
            u, v = v, u
            nu, nv = nv, nu
        dot = u[0] * v[0] + u[1] * v[1]
        mu = round_div(dot, nu)
        if mu == 0:
            break
        v = (v[0] - mu * u[0], v[1] - mu * u[1])
    # Ensure positive determinant a1*b2 - b1*a2 == +n
    det = u[0] * v[1] - u[1] * v[0]
    if det < 0:
        v = (-v[0], -v[1])
    return u, v


def glv_decompose(k, v1, v2, n_ord):
    """
    Exact Babai nearest-plane 2D GLV decomposition k == k1 + k2*lambda (mod n).
    Given det(v1, v2) = a1*b2 - b1*a2 = +n:
      (k, 0) = (b2*k / n)*v1 + (-b1*k / n)*v2.
    """
    a1, b1 = v1
    a2, b2 = v2
    c1 = round_div(b2 * k, n_ord)
    c2 = round_div(-b1 * k, n_ord)
    k1 = k - c1 * a1 - c2 * a2
    k2 = -c1 * b1 - c2 * b2
    return k1, k2


def precompute_shamir_table(base_aff):
    """
    Precompute {G, phi(G), G + phi(G), G - phi(G)} and their negations in affine form.
    Cost: 2 curve additions (G + phi(G) and G - phi(G)); phi(G) is 1 field mul.
    """
    phi_g = phi_map(base_aff)
    neg_g = affine_neg(base_aff)
    neg_phi_g = affine_neg(phi_g)
    g_plus_phi = jac_to_affine(jac_add_affine((base_aff[0], base_aff[1], 1), phi_g))
    g_minus_phi = jac_to_affine(jac_add_affine((base_aff[0], base_aff[1], 1), neg_phi_g))
    return {
        (1, 0): base_aff,
        (-1, 0): neg_g,
        (0, 1): phi_g,
        (0, -1): neg_phi_g,
        (1, 1): g_plus_phi,
        (-1, -1): affine_neg(g_plus_phi),
        (1, -1): g_minus_phi,
        (-1, 1): affine_neg(g_minus_phi),
    }


def scalar_mul_glv_shamir(k, v1, v2, table):
    """
    Joint 2D GLV + Shamir's simultaneous double-and-add using precomputed table.
    Handles all sign combinations via free affine negation (-P = (x, -y)).
    Returns (affine_point, online_adds, online_dbls, k1, k2).
    """
    k_red = k % N
    if k_red == 0:
        return None, 0, 0, 0, 0
    k1, k2 = glv_decompose(k_red, v1, v2, N)
    sgn1 = 1 if k1 >= 0 else -1
    sgn2 = 1 if k2 >= 0 else -1
    s1 = abs(k1)
    s2 = abs(k2)

    p1 = table[(sgn1, 0)]
    p2 = table[(0, sgn2)]
    p12 = table[(sgn1, sgn2)]

    bit_len = max(s1.bit_length(), s2.bit_length())
    if bit_len == 0:
        return None, 0, 0, k1, k2

    # Initialize accumulator at MSB (cost: 0 adds, 0 dbls)
    top = bit_len - 1
    b1 = (s1 >> top) & 1
    b2 = (s2 >> top) & 1
    if b1 and b2:
        init_pt = p12
    elif b1:
        init_pt = p1
    else:
        init_pt = p2
    acc = (init_pt[0], init_pt[1], 1)

    adds = 0
    dbls = 0
    for i in range(top - 1, -1, -1):
        acc = jac_double(acc)
        dbls += 1
        b1 = (s1 >> i) & 1
        b2 = (s2 >> i) & 1
        if b1 and b2:
            acc = jac_add_affine(acc, p12)
            adds += 1
        elif b1:
            acc = jac_add_affine(acc, p1)
            adds += 1
        elif b2:
            acc = jac_add_affine(acc, p2)
            adds += 1

    return jac_to_affine(acc), adds, dbls, k1, k2


def generate_scalars(count, tag):
    """Deterministically generate `count` uniform 256-bit scalars k in [1, N-1]."""
    out = []
    ctr = 0
    while len(out) < count:
        h = hashlib.sha256(tag + ctr.to_bytes(8, "big")).digest()
        ctr += 1
        cand = int.from_bytes(h, "big")
        if 1 <= cand < N:
            out.append(cand)
    return out


def main():
    violations = 0

    # 1. Domain & CM endomorphism certification
    g_on_curve = is_on_curve(G)
    nG, _, _ = scalar_mul_binary(N, G)
    nm1G, _, _ = scalar_mul_binary(N - 1, G)
    order_nG_is_O = (nG is None)
    order_nm1G_is_negG = (nm1G == affine_neg(G))
    beta_ok = (BETA != 1) and ((BETA * BETA + BETA + 1) % P == 0)
    lambda_ok = (LAMBDA != 1) and ((LAMBDA * LAMBDA + LAMBDA + 1) % N == 0)
    lamG, _, _ = scalar_mul_binary(LAMBDA, G)
    phi_eq_lamG = (phi_map(G) == lamG) and is_on_curve(lamG)

    for ok in (g_on_curve, order_nG_is_O, order_nm1G_is_negG, beta_ok, lambda_ok, phi_eq_lamG):
        if not ok:
            violations += 1

    # 2. Gauss-reduced GLV basis & provable Babai bound
    v1, v2 = gauss_reduce_glv(N, LAMBDA)
    a1, b1 = v1
    a2, b2 = v2
    basis_ker_ok = ((a1 + b1 * LAMBDA) % N == 0) and ((a2 + b2 * LAMBDA) % N == 0)
    basis_det_ok = (a1 * b2 - b1 * a2 == N)
    bound_128 = 1 << 128
    # Provable worst-case Babai upper bound: (|a1| + |a2|)/2 and (|b1| + |b2|)/2
    babai_max_k1_bound = (abs(a1) + abs(a2) + 1) // 2
    babai_max_k2_bound = (abs(b1) + abs(b2) + 1) // 2
    provable_lt_2_128 = (babai_max_k1_bound < bound_128) and (babai_max_k2_bound < bound_128)
    for ok in (basis_ker_ok, basis_det_ok, provable_lt_2_128):
        if not ok:
            violations += 1

    table = precompute_shamir_table(G)
    table_on_curve = all(is_on_curve(pt) for pt in table.values())
    if not table_on_curve:
        violations += 1

    # 3. Evaluate 200 deterministic random 256-bit scalars
    scalars = generate_scalars(N_TRIALS, SEED_TAG)
    congruence_ok = 0
    bound_128_ok = 0
    point_eq_ok = 0
    dbls_le_128_ok = 0

    bin_adds_sum = 0
    bin_dbls_sum = 0
    glv_adds_sum = 0
    glv_dbls_sum = 0
    max_glv_dbls = 0
    max_glv_bits = 0
    sign_quadrants = {(+1, +1): 0, (+1, -1): 0, (-1, +1): 0, (-1, -1): 0}

    for k in scalars:
        pt_bin, b_adds, b_dbls = scalar_mul_binary(k, G)
        pt_glv, g_adds, g_dbls, k1, k2 = scalar_mul_glv_shamir(k, v1, v2, table)

        if (k1 + k2 * LAMBDA - k) % N == 0:
            congruence_ok += 1
        else:
            violations += 1

        max_comp = max(abs(k1), abs(k2))
        if max_comp < bound_128:
            bound_128_ok += 1
        else:
            violations += 1
        max_glv_bits = max(max_glv_bits, max_comp.bit_length())

        if pt_glv == pt_bin and is_on_curve(pt_glv):
            point_eq_ok += 1
        else:
            violations += 1

        if g_dbls <= 128:
            dbls_le_128_ok += 1
        else:
            violations += 1
        max_glv_dbls = max(max_glv_dbls, g_dbls)

        q_key = (1 if k1 >= 0 else -1, 1 if k2 >= 0 else -1)
        sign_quadrants[q_key] += 1

        bin_adds_sum += b_adds
        bin_dbls_sum += b_dbls
        glv_adds_sum += g_adds
        glv_dbls_sum += g_dbls

    # 4. Edge-case scalars (all sign/zero component combinations)
    edge_scalars = [1, 2, LAMBDA, N - 1, N - LAMBDA, (1 << 255) - 1]
    edge_ok = 0
    for k in edge_scalars:
        pt_bin, _, _ = scalar_mul_binary(k, G)
        pt_glv, _, g_dbls, k1, k2 = scalar_mul_glv_shamir(k, v1, v2, table)
        if (
            pt_glv == pt_bin
            and (k1 + k2 * LAMBDA - k) % N == 0
            and max(abs(k1), abs(k2)) < bound_128
            and g_dbls <= 128
        ):
            edge_ok += 1
        else:
            violations += 1

    mean_bin_adds = bin_adds_sum / N_TRIALS
    mean_bin_dbls = bin_dbls_sum / N_TRIALS
    mean_bin_tot = mean_bin_adds + mean_bin_dbls

    mean_glv_adds = glv_adds_sum / N_TRIALS
    mean_glv_dbls = glv_dbls_sum / N_TRIALS
    mean_glv_tot = mean_glv_adds + mean_glv_dbls
    mean_glv_tot_with_precomp = mean_glv_tot + 2.0

    dbl_reduction_pct = 100.0 * (1.0 - mean_glv_dbls / mean_bin_dbls)
    add_reduction_pct = 100.0 * (1.0 - mean_glv_adds / mean_bin_adds)
    tot_reduction_pct = 100.0 * (1.0 - mean_glv_tot / mean_bin_tot)
    tot_reduction_with_precomp_pct = 100.0 * (1.0 - mean_glv_tot_with_precomp / mean_bin_tot)

    dbl_meets_50pct = (dbl_reduction_pct >= 50.0)
    tot_meets_35pct = (tot_reduction_pct >= 35.0) and (tot_reduction_with_precomp_pct >= 35.0)
    if not (dbl_meets_50pct and tot_meets_35pct):
        violations += 1

    out = {
        "task": "T-8509",
        "curve": "secp256k1",
        "g_on_curve": g_on_curve,
        "order_nG_is_O": order_nG_is_O,
        "order_nm1G_is_negG": order_nm1G_is_negG,
        "beta_ok": beta_ok,
        "lambda_ok": lambda_ok,
        "phi_eq_lamG": phi_eq_lamG,
        "basis_ker_ok": basis_ker_ok,
        "basis_det_ok": basis_det_ok,
        "v1_a1_hex": hex(a1),
        "v1_b1_hex": hex(b1),
        "v2_a2_hex": hex(a2),
        "v2_b2_hex": hex(b2),
        "provable_babai_lt_2_128": provable_lt_2_128,
        "table_on_curve": table_on_curve,
        "n_trials": N_TRIALS,
        "congruence_ok": congruence_ok,
        "bound_128_ok": bound_128_ok,
        "point_eq_ok": point_eq_ok,
        "dbls_le_128_ok": dbls_le_128_ok,
        "max_glv_bits": max_glv_bits,
        "max_glv_dbls": max_glv_dbls,
        "quad_pp": sign_quadrants[(1, 1)],
        "quad_pm": sign_quadrants[(1, -1)],
        "quad_mp": sign_quadrants[(-1, 1)],
        "quad_mm": sign_quadrants[(-1, -1)],
        "edge_checks": len(edge_scalars),
        "edge_ok": edge_ok,
        "mean_bin_dbls": round(mean_bin_dbls, 3),
        "mean_bin_adds": round(mean_bin_adds, 3),
        "mean_bin_tot": round(mean_bin_tot, 3),
        "mean_glv_dbls": round(mean_glv_dbls, 3),
        "mean_glv_adds": round(mean_glv_adds, 3),
        "mean_glv_tot": round(mean_glv_tot, 3),
        "mean_glv_tot_with_precomp": round(mean_glv_tot_with_precomp, 3),
        "dbl_reduction_pct": round(dbl_reduction_pct, 3),
        "add_reduction_pct": round(add_reduction_pct, 3),
        "tot_reduction_pct": round(tot_reduction_pct, 3),
        "tot_reduction_with_precomp_pct": round(tot_reduction_with_precomp_pct, 3),
        "dbl_meets_50pct": dbl_meets_50pct,
        "tot_meets_35pct": tot_meets_35pct,
        "violations": violations,
        "hypothesis_supported": (
            violations == 0
            and congruence_ok == N_TRIALS
            and bound_128_ok == N_TRIALS
            and point_eq_ok == N_TRIALS
            and dbls_le_128_ok == N_TRIALS
            and dbl_meets_50pct
            and tot_meets_35pct
        ),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

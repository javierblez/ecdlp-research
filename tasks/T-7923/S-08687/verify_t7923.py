#!/usr/bin/env python3
"""Pure-stdlib deterministic benchmark for T-7923: windowed NAF with 2D GLV
(a single shared odd-multiple table plus on-the-fly CM phi) on secp256k1.

All secp256k1 parameters (p, r, G, omega, lambda, GLV lattice basis) are
inline.  Tests 40 deterministic full 256-bit scalars k in [1, r-1] for
w in {2, 3, 4, 5}, compares exact curve points against affine reference [k]G,
and reports exact precomputation, online doubling/addition, density, and
optimal-window statistics in flat timing-free scalar ECDLP_RESULT_JSON.

Constant-factor scalar-multiplication arithmetic only; no o(sqrt(r)) claim.
"""
import json
import random

# --- Inline secp256k1 parameters (required by T-7923) ---
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
OMEGA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
A1 = 0x3086D221A7D46BCDE86C90E49284EB15
B1 = -0xE4437ED6010E88286F547FA90ABFE4C3
A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
B2 = 0x3086D221A7D46BCDE86C90E49284EB15


# --- Affine reference curve arithmetic ---
def aff_neg(Q):
    return None if Q is None else (Q[0], (-Q[1]) % P)


def aff_add(Q1, Q2):
    if Q1 is None:
        return Q2
    if Q2 is None:
        return Q1
    x1, y1 = Q1
    x2, y2 = Q2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_mul(k, Q):
    k %= R
    res = None
    cur = Q
    while k > 0:
        if k & 1:
            res = aff_add(res, cur)
        cur = aff_add(cur, cur)
        k >>= 1
    return res


# --- Jacobian arithmetic with exact doubling/addition counters ---
def jac_dbl(Q):
    if Q is None:
        return None
    X, Y, Z = Q
    if Y == 0 or Z == 0:
        return None
    Y2 = (Y * Y) % P
    S = (4 * X * Y2) % P
    M = (3 * X * X) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_add_mixed(Q, Paff):
    if Paff is None:
        return Q
    if Q is None:
        return (Paff[0], Paff[1], 1)
    X1, Y1, Z1 = Q
    x2, y2 = Paff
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


def glv_split(k):
    """Babai GLV decomposition k == k1 + LAM*k2 (mod R), half scalars < 2^128."""
    k %= R
    c1 = (B2 * k + R // 2) // R
    c2 = (-B1 * k + R // 2) // R
    k1 = k - c1 * A1 - c2 * A2
    k2 = -c1 * B1 - c2 * B2
    assert (k1 + LAM * k2 - k) % R == 0
    return k1, k2


def wnaf(k, w):
    """Width-w non-adjacent signed digit expansion, LSB-first.

    Digits are 0 or odd integers in [-(2^(w-1)-1), 2^(w-1)-1].
    """
    digits = []
    bound = 1 << w
    half = 1 << (w - 1)
    while k > 0:
        if k & 1:
            d = k % bound
            if d >= half:
                d -= bound
            digits.append(d)
            k -= d
        else:
            digits.append(0)
        k >>= 1
    return digits


def digits_value(digits):
    return sum(d << i for i, d in enumerate(digits))


def build_odd_table(w):
    """Single shared odd-multiple table {G, 3G, ..., (2^(w-1)-1)G};
    returns (table, precomp_doublings, precomp_additions)."""
    table_len = 1 << (w - 2)
    if w == 2:
        return [G], 0, 0
    # Compute 2G with one Jacobian doubling, then successive odd multiples
    # using mixed Jacobian additions with the affine theta=2G.
    twoG = jac_to_aff(jac_dbl((GX, GY, 1)))
    precomp_dbl = 1
    precomp_add = 0
    table = [G]
    cur = G
    for _ in range(1, table_len):
        cur_j = jac_add_mixed((cur[0], cur[1], 1), twoG)
        precomp_add += 1
        cur = jac_to_aff(cur_j)
        table.append(cur)
    return table, precomp_dbl, precomp_add


def eval_glv_wnaf(k, table, w):
    """Evaluate k*G via 2D GLV + interleaved w-NAF with single shared table."""
    k1, k2 = glv_split(k)
    s1 = 1 if k1 >= 0 else -1
    s2 = 1 if k2 >= 0 else -1
    a1, a2 = abs(k1), abs(k2)
    d1 = wnaf(a1, w)
    d2 = wnaf(a2, w)
    if digits_value(d1) != a1 or digits_value(d2) != a2:
        raise RuntimeError("wNAF recoding mismatch")
    # Check signed digit bounds.
    half = 1 << (w - 1)
    for d in d1 + d2:
        if d != 0 and (d % 2 == 0 or abs(d) >= half):
            raise RuntimeError("invalid wNAF digit")
    L = max(len(d1), len(d2))
    acc = None
    dbls = 0
    adds = 0
    nnz = 0
    phi_ops = 0
    for pos in range(L - 1, -1, -1):
        if acc is not None:
            acc = jac_dbl(acc)
            dbls += 1
        if pos < len(d1):
            d = d1[pos]
            if d != 0:
                base = table[abs(d) // 2]
                factor = (1 if d > 0 else -1) * s1
                pt = base if factor > 0 else aff_neg(base)
                if acc is None:
                    acc = (pt[0], pt[1], 1)
                else:
                    acc = jac_add_mixed(acc, pt)
                adds += 1
                nnz += 1
        if pos < len(d2):
            d = d2[pos]
            if d != 0:
                base = table[abs(d) // 2]
                # On-the-fly CM endomorphism phi(x,y)=(omega*x,y).
                phi_base = ((OMEGA * base[0]) % P, base[1])
                phi_ops += 1
                factor = (1 if d > 0 else -1) * s2
                pt = phi_base if factor > 0 else aff_neg(phi_base)
                if acc is None:
                    acc = (pt[0], pt[1], 1)
                else:
                    acc = jac_add_mixed(acc, pt)
                adds += 1
                nnz += 1
    return jac_to_aff(acc), dbls, adds, nnz, len(d1) + len(d2), phi_ops


def main():
    violations = 0
    assert (GY * GY - (pow(GX, 3, P) + 7)) % P == 0
    assert (OMEGA * OMEGA + OMEGA + 1) % P == 0
    assert (LAM * LAM + LAM + 1) % R == 0
    assert (A1 + LAM * B1) % R == 0 and (A2 + LAM * B2) % R == 0
    assert aff_mul(LAM, G) == ((OMEGA * GX) % P, GY)

    trials = 40
    rng = random.Random(79232026)
    scalars = [rng.randrange(1, R) for _ in range(trials)]
    refs = [aff_mul(k, G) for k in scalars]

    out = {
        "task": "T-7923",
        "ok": True,
        "violations": 0,
        "trials": trials,
        "secp256k1_parameters_inline": True,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "optimal_w": 0,
        "optimal_w_total_ops_incl_precomp": 0.0,
    }

    total_ops_list = []
    for w in (2, 3, 4, 5):
        table, pre_d, pre_a = build_odd_table(w)
        pre_total = pre_d + pre_a
        matches = 0
        dbl_sum = add_sum = nnz_sum = pos_sum = phi_sum = 0
        for idx, k in enumerate(scalars):
            pt, dbl, adds, nnz, positions, phis = eval_glv_wnaf(k, table, w)
            if pt == refs[idx]:
                matches += 1
            else:
                violations += 1
            dbl_sum += dbl
            add_sum += adds
            nnz_sum += nnz
            pos_sum += positions
            phi_sum += phis

        mean_dbl = round(dbl_sum / trials, 4)
        mean_add = round(add_sum / trials, 4)
        mean_pos = round(pos_sum / trials, 4)
        emp_density = round(nnz_sum / pos_sum, 4)
        theo_density = round(1.0 / (w + 1), 4)
        theo_add_target = round(256.0 / (w + 1), 4)
        total_ops_incl = round(pre_total + mean_dbl + mean_add, 4)
        total_ops_amort = round(pre_total / trials + mean_dbl + mean_add, 4)
        total_ops_list.append((total_ops_incl, w))

        pre = f"w{w}_"
        out[pre + "table_entries"] = len(table)
        out[pre + "precomp_doublings"] = pre_d
        out[pre + "precomp_additions"] = pre_a
        out[pre + "precomp_total_ops"] = pre_total
        out[pre + "matches"] = matches
        out[pre + "online_doublings_mean"] = mean_dbl
        out[pre + "online_additions_mean"] = mean_add
        out[pre + "online_total_ops_mean"] = round(mean_dbl + mean_add, 4)
        out[pre + "theoretical_additions_256_over_w_plus_1"] = theo_add_target
        out[pre + "additions_over_theoretical"] = round(mean_add / theo_add_target, 4)
        out[pre + "nonzero_digit_density"] = emp_density
        out[pre + "theoretical_digit_density"] = theo_density
        out[pre + "mean_recoded_digit_positions"] = mean_pos
        out[pre + "mean_phi_field_muls"] = round(phi_sum / trials, 4)
        out[pre + "total_ops_incl_precomp_mean"] = total_ops_incl
        out[pre + "total_ops_amortized_40_mean"] = total_ops_amort

    optimal_total, optimal_w = min(total_ops_list)
    out["optimal_w"] = optimal_w
    out["optimal_w_total_ops_incl_precomp"] = optimal_total
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and all(out[f"w{w}_matches"] == trials for w in (2, 3, 4, 5))
    )
    print(
        f"T-7923 GLV-NAF secp256k1: matches="
        + ",".join(f"w{w}:{out[f'w{w}_matches']}/40" for w in (2, 3, 4, 5))
        + f" optimal_w={optimal_w} total_ops={optimal_total} violations={violations}"
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

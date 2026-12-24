#!/usr/bin/env python3
"""Pure-stdlib deterministic companion verifier for T-7921 (J0-GLV-Comb.1 / R908):
Cross-checks 4-column fixed-base comb, shared-table 2D GLV-comb evaluation,
8x doubling reduction (32 vs 255 doublings), and the 2^(4d) scalar-range bound
on inline secp256k1.
"""
import json
import random

# Inline secp256k1 (j = 0 CM curve y^2 = x^3 + 7)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

# secp256k1 GLV lattice basis: v1 = (a1, b1), v2 = (a2, b2) with a_i + LAM*b_i == 0 (mod R)
A1 = 0x3086D221A7D46BCDE86C90E49284EB15
B1 = -0xE4437ED6010E88286F547FA90ABFE4C3
A2 = 0x114CA50F7A8E2F3F657C1108D9D44CFD8
B2 = 0x3086D221A7D46BCDE86C90E49284EB15


def ec_add(P1, P2, counters=None):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            if counters is not None:
                counters["add"] += 1
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
        if counters is not None:
            counters["dbl"] += 1
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
        if counters is not None:
            counters["add"] += 1
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def ec_phi(Pt):
    return None if Pt is None else ((BETA * Pt[0]) % P, Pt[1])


def ec_mul_bin(k, Pt, counters=None):
    k %= R
    res = None
    cur = Pt
    for bit in range(k.bit_length() - 1, -1, -1):
        if res is not None:
            res = ec_add(res, res, counters)
        if (k >> bit) & 1:
            res = ec_add(res, cur, counters)
    return res


def glv_split(k):
    """Babai rounding GLV split: k == k1 + LAM * k2 (mod R), |k1|, |k2| < 2^128."""
    c1 = (B2 * k + R // 2) // R
    c2 = (-B1 * k + R // 2) // R
    k1 = k - c1 * A1 - c2 * A2
    k2 = -c1 * B1 - c2 * B2
    assert (k1 + LAM * k2 - k) % R == 0
    return k1, k2


def encode_comb4(val, d=32):
    assert 0 <= val < (1 << (4 * d))
    cols = []
    for i in range(d - 1, -1, -1):
        b0 = (val >> i) & 1
        b1 = (val >> (d + i)) & 1
        b2 = (val >> (2 * d + i)) & 1
        b3 = (val >> (3 * d + i)) & 1
        cols.append((b0, b1, b2, b3))
    return cols


def eval_comb4_scalar(cols, d=32):
    rad = 1 << d
    acc = 0
    for b0, b1, b2, b3 in cols:
        w = b0 + rad * b1 + (rad * rad) * b2 + (rad * rad * rad) * b3
        acc = 2 * acc + w
    return acc


def build_comb4_table(base, d=32):
    """Single 16-entry 4-column fixed-base comb table for base point."""
    bases = [base]
    cur = base
    for _ in range(3):
        for _ in range(d):
            cur = ec_add(cur, cur)
        bases.append(cur)
    table = [None] * 16
    for mask in range(1, 16):
        pt = None
        for bit in range(4):
            if (mask >> bit) & 1:
                pt = ec_add(pt, bases[bit])
        table[mask] = pt
    return table


def glv_comb4_mul(k, table, d=32, counters=None):
    """Single-loop 2D GLV + 4-column shared-table comb scalar multiplication."""
    k1, k2 = glv_split(k)
    s1 = k1 < 0
    s2 = k2 < 0
    a1 = -k1 if s1 else k1
    a2 = -k2 if s2 else k2
    assert a1 < (1 << (4 * d)) and a2 < (1 << (4 * d))
    cols1 = encode_comb4(a1, d)
    cols2 = encode_comb4(a2, d)
    acc = None
    for (b0, b1, b2, b3), (c0, c1, c2, c3) in zip(cols1, cols2):
        if acc is not None:
            acc = ec_add(acc, acc, counters)
        m1 = b0 | (b1 << 1) | (b2 << 2) | (b3 << 3)
        m2 = c0 | (c1 << 1) | (c2 << 2) | (c3 << 3)
        if m1:
            pt1 = table[m1]
            if s1:
                pt1 = ec_neg(pt1)
            acc = ec_add(acc, pt1, counters)
        if m2:
            pt2 = ec_phi(table[m2])
            if s2:
                pt2 = ec_neg(pt2)
            acc = ec_add(acc, pt2, counters)
    return acc


def main():
    violations = 0
    assert (GY * GY - (pow(GX, 3, P) + 7)) % P == 0
    assert (BETA * BETA + BETA + 1) % P == 0
    assert (LAM * LAM + LAM + 1) % R == 0
    assert ec_phi(G) == ec_mul_bin(LAM, G)
    assert (A1 + LAM * B1) % R == 0 and (A2 + LAM * B2) % R == 0

    d = 32
    table = build_comb4_table(G, d=d)
    assert len(table) == 16

    rng = random.Random(79212026)
    trials = 50
    matches = 0
    range_checks = 0
    comb_dbl_sum = 0
    comb_add_sum = 0
    bin_dbl_sum = 0
    bin_add_sum = 0

    for _ in range(trials):
        k = rng.randrange(1, R)
        # Check scalar range bound on both GLV halves
        k1, k2 = glv_split(k)
        a1, a2 = abs(k1), abs(k2)
        cols1 = encode_comb4(a1, d)
        cols2 = encode_comb4(a2, d)
        if (
            eval_comb4_scalar(cols1, d) == a1
            and eval_comb4_scalar(cols2, d) == a2
            and 0 <= a1 < (1 << (4 * d))
            and 0 <= a2 < (1 << (4 * d))
        ):
            range_checks += 1
        else:
            violations += 1

        c_comb = {"dbl": 0, "add": 0}
        c_bin = {"dbl": 0, "add": 0}
        pt_comb = glv_comb4_mul(k, table, d=d, counters=c_comb)
        pt_bin = ec_mul_bin(k, G, counters=c_bin)
        if pt_comb == pt_bin and c_comb["dbl"] <= d:
            matches += 1
        else:
            violations += 1
        comb_dbl_sum += c_comb["dbl"]
        comb_add_sum += c_comb["add"]
        bin_dbl_sum += c_bin["dbl"]
        bin_add_sum += c_bin["add"]

    mean_comb_dbl = round(comb_dbl_sum / trials, 4)
    mean_bin_dbl = round(bin_dbl_sum / trials, 4)
    dbl_reduction = round(bin_dbl_sum / comb_dbl_sum, 4)

    out = {
        "task": "T-7921",
        "ok": violations == 0 and matches == trials and range_checks == trials,
        "violations": violations,
        "comb_d": d,
        "table_entries_shared": len(table),
        "trials": trials,
        "glv_comb4_matches": matches,
        "scalar_range_checks": range_checks,
        "mean_comb4_doublings": mean_comb_dbl,
        "mean_comb4_additions": round(comb_add_sum / trials, 4),
        "mean_binary_doublings": mean_bin_dbl,
        "mean_binary_additions": round(bin_add_sum / trials, 4),
        "doubling_reduction_vs_binary": dbl_reduction,
        "named_curve_required_by_task": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7921 J0-GLV-Comb.1: matches={matches}/{trials} range={range_checks}/{trials} "
        f"dbl={mean_comb_dbl} vs {mean_bin_dbl} ({dbl_reduction}x) violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

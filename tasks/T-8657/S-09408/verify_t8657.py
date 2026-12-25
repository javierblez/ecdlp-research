#!/usr/bin/env python3
"""Deterministic pure-stdlib verifier for T-8657:
Double-base number system (DBNS) {2^a 3^b} monotone chains (b <= 40) on exact
certified secp256k1 (y^2 = x^3 + 7 over F_p) using exact a = 0 Jacobian doubling
(3M + 4S), tripling (6M + 7S), and mixed Jacobian+affine addition (7M + 4S).
Compares:
  - Standard binary double-and-add
  - Binary NAF
  - Greedy monotone DBNS (b <= 40, unrestricted b-step)
  - Bounded-step greedy monotone DBNS (b <= 40, max_db = 2)
  - Doche-Habsieger tree monotone DBNS (b <= 40, beam = 8)
Across 100 deterministic random 256-bit scalars (integer reconstruction, strict
monotonicity, addition/doubling/tripling and exact M/S counts) and 50 scalars
for exact secp256k1 curve-point equality [k]_DBNS G == [k]_bin G.
"""
import json
import random

# Exact secp256k1 parameters
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
NEG_G = (GX, (-GY) % P)

POW3 = [3**b for b in range(60)]


def is_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + 7)) % P == 0


def aff_from_jac(jpt):
    if jpt is None or jpt[2] == 0:
        return None
    X, Y, Z = jpt
    zi = pow(Z, P - 2, P)
    zi2 = (zi * zi) % P
    zi3 = (zi2 * zi) % P
    return ((X * zi2) % P, (Y * zi3) % P)


def jdbl_counted(jpt, counts):
    """Exact a = 0 Jacobian doubling: 3M + 4S."""
    if jpt is None or jpt[1] == 0 or jpt[2] == 0:
        return None
    X1, Y1, Z1 = jpt
    A = (X1 * X1) % P        # 1S
    B = (Y1 * Y1) % P        # 2S
    C = (B * B) % P          # 3S
    D = (4 * X1 * B) % P     # 1M
    E = (3 * A) % P
    F = (E * E) % P          # 4S
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P  # 2M
    Z3 = (2 * Y1 * Z1) % P   # 3M
    counts[0] += 3
    counts[1] += 4
    counts[2] += 1  # doublings
    return (X3, Y3, Z3)


def jtpl_counted(jpt, counts):
    """Exact a = 0 Jacobian tripling: 6M + 7S."""
    if jpt is None or jpt[1] == 0 or jpt[2] == 0:
        return None
    X1, Y1, Z1 = jpt
    XX = (X1 * X1) % P       # 1S
    YY = (Y1 * Y1) % P       # 2S
    YYYY = (YY * YY) % P     # 3S
    M = (3 * XX) % P
    MM = (M * M) % P         # 4S
    t1 = (X1 + YY) % P
    E = (6 * (t1 * t1 - XX - YYYY) - MM) % P  # 5S
    if E == 0:
        return None
    EE = (E * E) % P         # 6S
    T = (16 * YYYY) % P
    t2 = (M + E) % P
    U = (t2 * t2 - MM - EE - T) % P           # 7S
    X3 = (4 * (X1 * EE - 4 * YY * U)) % P     # 1M, 2M
    Y3 = (8 * Y1 * (U * (T - U) - E * EE)) % P  # 3M, 4M, 5M
    Z3 = (2 * Z1 * E) % P    # 6M
    counts[0] += 6
    counts[1] += 7
    counts[3] += 1  # triplings
    return (X3, Y3, Z3)


def jmadd_counted(jpt, pt, counts):
    """Exact mixed Jacobian + affine (Z2 = 1) addition: 7M + 4S (madd-2007-bl)."""
    if jpt is None:
        return None if pt is None else (pt[0], pt[1], 1)
    if pt is None:
        return jpt
    X1, Y1, Z1 = jpt
    X2, Y2 = pt
    Z1Z1 = (Z1 * Z1) % P     # 1S
    U2 = (X2 * Z1Z1) % P     # 1M
    S2 = (Y2 * Z1 * Z1Z1) % P  # 2M, 3M
    if U2 == X1:
        if S2 == Y1:
            return jdbl_counted(jpt, counts)
        return None
    H = (U2 - X1) % P
    HH = (H * H) % P         # 2S
    I = (4 * HH) % P
    J = (H * I) % P          # 4M
    r = (2 * (S2 - Y1)) % P
    V = (X1 * I) % P         # 5M
    X3 = (r * r - J - 2 * V) % P  # 3S
    Y3 = (r * (V - X3) - 2 * Y1 * J) % P  # 6M, 7M
    t3 = (Z1 + H) % P
    Z3 = (t3 * t3 - Z1Z1 - HH) % P  # 4S
    counts[0] += 7
    counts[1] += 4
    counts[4] += 1  # additions
    return (X3, Y3, Z3)


def scalar_mul_bin(k: int, pt):
    """Exact unreduced MSB-first binary double-and-add (returns (aff_pt, counts))."""
    counts = [0, 0, 0, 0, 0]  # [M, S, dbl, tpl, add]
    if k == 0 or pt is None:
        return None, counts
    bits = bin(k)[2:]
    acc = (pt[0], pt[1], 1)
    for ch in bits[1:]:
        acc = jdbl_counted(acc, counts)
        if ch == "1":
            acc = jmadd_counted(acc, pt, counts)
    return aff_from_jac(acc), counts


def int_naf(k: int):
    digs = []
    n = k
    while n > 0:
        if n & 1:
            d = 2 - (n & 3)
            n -= d
            digs.append(d)
        else:
            digs.append(0)
        n >>= 1
    return digs


def scalar_mul_naf(k: int, pt):
    counts = [0, 0, 0, 0, 0]
    digs = int_naf(k)
    neg_pt = (pt[0], (-pt[1]) % P)
    acc = None
    for d in reversed(digs):
        if acc is not None:
            acc = jdbl_counted(acc, counts)
        if d == 1:
            acc = jmadd_counted(acc, pt, counts)
        elif d == -1:
            acc = jmadd_counted(acc, neg_pt, counts)
    return aff_from_jac(acc), counts


def greedy_dbns(k: int, b_max: int = 40, max_db=None):
    """Greedy monotone DBNS chain k = sum s_i * 2^{a_i} * 3^{b_i} with b_i <= b_max,
    a_1 >= a_2 >= ... >= 0, b_1 >= b_2 >= ... >= 0.
    """
    terms = []
    sign = 1
    a_max = k.bit_length() + 1
    rem = k
    while rem > 0:
        best_diff = rem
        best_a = 0
        best_b = 0
        best_val = 1
        b_lo = 0 if max_db is None else max(0, b_max - max_db)
        if POW3[b_lo] > (rem << 1):
            b_lo = 0
        for b in range(b_lo, b_max + 1):
            p3 = POW3[b]
            if p3 > (rem << 1):
                break
            a0 = rem.bit_length() - p3.bit_length()
            for a in (a0 - 1, a0, a0 + 1):
                if 0 <= a <= a_max:
                    val = p3 << a
                    diff = abs(rem - val)
                    if diff < best_diff:
                        best_diff = diff
                        best_a = a
                        best_b = b
                        best_val = val
        terms.append((sign, best_a, best_b))
        if rem >= best_val:
            rem = rem - best_val
        else:
            rem = best_val - rem
            sign = -sign
        a_max = best_a
        b_max = best_b
    return terms


def tree_dbns(k: int, beam: int = 8, b_cap: int = 40):
    """Doche-Habsieger bottom-up tree monotone DBNS chain with b_i <= b_cap."""
    def strip23(v, a, b):
        while (v & 1) == 0:
            v >>= 1
            a += 1
        while b < b_cap and v % 3 == 0:
            v //= 3
            b += 1
        return v, a, b

    v0, a0, b0 = strip23(k, 0, 0)
    frontier = [(v0, 1, a0, b0, ())]
    for _ in range(120):
        for v, s, a, b, t in frontier:
            if v == 1:
                return list(reversed(t + ((s, a, b),)))
        nxt = {}
        for v, s, a, b, t in frontier:
            for ds in (1, -1):
                nv = v - ds
                if nv == 0:
                    return list(reversed(t + ((s * ds, a, b),)))
                ns = s if nv > 0 else -s
                nv = abs(nv)
                nv2, na, nb = strip23(nv, a, b)
                if nv2 not in nxt:
                    nxt[nv2] = (nv2, ns, na, nb, t + ((s * ds, a, b),))
        frontier = sorted(nxt.values(), key=lambda x: x[0])[:beam]
    raise RuntimeError("tree_dbns did not terminate")


def eval_dbns_chain(chain, pt):
    """Evaluate monotone DBNS chain via Horner scheme using exact a=0 doubling,
    tripling, and mixed Jacobian+affine addition.
    """
    counts = [0, 0, 0, 0, 0]  # [M, S, dbl, tpl, add]
    neg_pt = (pt[0], (-pt[1]) % P)
    s0, a_prev, b_prev = chain[0]
    acc = (pt[0], pt[1], 1) if s0 == 1 else (neg_pt[0], neg_pt[1], 1)
    for s, a, b in chain[1:]:
        for _ in range(a_prev - a):
            acc = jdbl_counted(acc, counts)
        for _ in range(b_prev - b):
            acc = jtpl_counted(acc, counts)
        acc = jmadd_counted(acc, pt if s == 1 else neg_pt, counts)
        a_prev, b_prev = a, b
    for _ in range(a_prev):
        acc = jdbl_counted(acc, counts)
    for _ in range(b_prev):
        acc = jtpl_counted(acc, counts)
    return aff_from_jac(acc), counts


def check_chain(k: int, chain, b_cap: int) -> bool:
    rec = 0
    for s, a, b in chain:
        if s not in (-1, 1) or a < 0 or b < 0 or b > b_cap:
            return False
        rec += s * (POW3[b] << a)
    if rec != k:
        return False
    for i in range(len(chain) - 1):
        if chain[i][1] < chain[i + 1][1] or chain[i][2] < chain[i + 1][2]:
            return False
    return True


def main() -> None:
    violations = 0

    # 1. Certify secp256k1 generator and Jacobian formulas
    g_on_curve = 1 if is_on_curve(G) else 0
    ng, _ = scalar_mul_bin(N, G)
    nm1g, _ = scalar_mul_bin(N - 1, G)
    g_order_ok = 1 if (ng is None and nm1g == NEG_G) else 0
    # Cross-check jtpl against 3*Q on nontrivial Jacobian point Q = 7*G (Z != 1)
    dummy = [0, 0, 0, 0, 0]
    q_jac = jmadd_counted(jdbl_counted(jmadd_counted(jdbl_counted(jdbl_counted((GX, GY, 1), dummy), dummy), G, dummy), dummy), G, dummy)
    q_aff = aff_from_jac(q_jac)
    tpl_formula_ok = 1 if (aff_from_jac(jtpl_counted(q_jac, dummy)) == aff_from_jac(jmadd_counted(jdbl_counted(q_jac, dummy), q_aff, dummy))) else 0
    if not (g_on_curve and g_order_ok and tpl_formula_ok):
        violations += 1

    # 2. Benchmark across 100 deterministic random 256-bit scalars
    rng = random.Random(20268657)
    n_scalars = 100
    n_curve = 50
    scalars = [rng.randrange(1, N) for _ in range(n_scalars)]

    methods = ("bin", "naf", "dbns_greedy_unr", "dbns_greedy_b2", "dbns_tree_b8")
    recon_ok = {m: 0 for m in methods}
    curve_ok = {m: 0 for m in methods}
    adds_sum = {m: 0 for m in methods}
    dbls_sum = {m: 0 for m in methods}
    tpls_sum = {m: 0 for m in methods}
    m_sum = {m: 0 for m in methods}
    s_sum = {m: 0 for m in methods}
    adds_max = {m: 0 for m in methods}

    for idx, k in enumerate(scalars):
        # Binary
        b_adds = k.bit_count() - 1
        b_dbls = k.bit_length() - 1
        recon_ok["bin"] += 1
        adds_sum["bin"] += b_adds
        dbls_sum["bin"] += b_dbls
        adds_max["bin"] = max(adds_max["bin"], b_adds)
        m_sum["bin"] += 3 * b_dbls + 7 * b_adds
        s_sum["bin"] += 4 * b_dbls + 4 * b_adds

        # NAF
        naf_d = int_naf(k)
        if sum(d << i for i, d in enumerate(naf_d)) == k:
            recon_ok["naf"] += 1
        else:
            violations += 1
        n_adds = sum(1 for d in naf_d if d != 0) - 1
        n_dbls = len(naf_d) - 1
        adds_sum["naf"] += n_adds
        dbls_sum["naf"] += n_dbls
        adds_max["naf"] = max(adds_max["naf"], n_adds)
        m_sum["naf"] += 3 * n_dbls + 7 * n_adds
        s_sum["naf"] += 4 * n_dbls + 4 * n_adds

        # Three monotone DBNS encoders (all strictly b <= 40)
        chains = {
            "dbns_greedy_unr": greedy_dbns(k, b_max=40, max_db=None),
            "dbns_greedy_b2": greedy_dbns(k, b_max=40, max_db=2),
            "dbns_tree_b8": tree_dbns(k, beam=8, b_cap=40),
        }
        for name, ch in chains.items():
            if check_chain(k, ch, 40):
                recon_ok[name] += 1
            else:
                violations += 1
            ca = len(ch) - 1
            cd = ch[0][1]
            ct = ch[0][2]
            adds_sum[name] += ca
            dbls_sum[name] += cd
            tpls_sum[name] += ct
            adds_max[name] = max(adds_max[name], ca)
            m_sum[name] += 3 * cd + 6 * ct + 7 * ca
            s_sum[name] += 4 * cd + 7 * ct + 4 * ca

        # Exact secp256k1 point equality & live instrumented M/S check on first 50 scalars
        if idx < n_curve:
            ref_pt, b_cnt = scalar_mul_bin(k, G)
            if ref_pt is not None and is_on_curve(ref_pt):
                curve_ok["bin"] += 1
            else:
                violations += 1
            if b_cnt[0] != 3 * b_dbls + 7 * b_adds or b_cnt[1] != 4 * b_dbls + 4 * b_adds:
                violations += 1

            naf_pt, n_cnt = scalar_mul_naf(k, G)
            if naf_pt == ref_pt and n_cnt[0] == 3 * n_dbls + 7 * n_adds and n_cnt[1] == 4 * n_dbls + 4 * n_adds:
                curve_ok["naf"] += 1
            else:
                violations += 1

            for name, ch in chains.items():
                pt_c, c_cnt = eval_dbns_chain(ch, G)
                ca, cd, ct = len(ch) - 1, ch[0][1], ch[0][2]
                if (
                    pt_c == ref_pt
                    and c_cnt[0] == 3 * cd + 6 * ct + 7 * ca
                    and c_cnt[1] == 4 * cd + 7 * ct + 4 * ca
                ):
                    curve_ok[name] += 1
                else:
                    violations += 1

    def avg(d, m):
        return round(d[m] / n_scalars, 4)

    def meq(m):
        return round((m_sum[m] + 0.8 * s_sum[m]) / n_scalars, 2)

    bin_avg_adds = adds_sum["bin"] / n_scalars

    res = {
        "bin_mean_adds": avg(adds_sum, "bin"),
        "bin_mean_dbls": avg(dbls_sum, "bin"),
        "bin_mean_m": avg(m_sum, "bin"),
        "bin_mean_meq": meq("bin"),
        "bin_mean_s": avg(s_sum, "bin"),
        "curve_bin_ok": curve_ok["bin"],
        "curve_dbns_greedy_b2_ok": curve_ok["dbns_greedy_b2"],
        "curve_dbns_greedy_unr_ok": curve_ok["dbns_greedy_unr"],
        "curve_dbns_tree_b8_ok": curve_ok["dbns_tree_b8"],
        "curve_naf_ok": curve_ok["naf"],
        "dbns_greedy_b2_add_reduction_pct": round(100.0 * (1.0 - (adds_sum["dbns_greedy_b2"] / n_scalars) / bin_avg_adds), 4),
        "dbns_greedy_b2_max_adds": adds_max["dbns_greedy_b2"],
        "dbns_greedy_b2_mean_adds": avg(adds_sum, "dbns_greedy_b2"),
        "dbns_greedy_b2_mean_dbls": avg(dbls_sum, "dbns_greedy_b2"),
        "dbns_greedy_b2_mean_m": avg(m_sum, "dbns_greedy_b2"),
        "dbns_greedy_b2_mean_meq": meq("dbns_greedy_b2"),
        "dbns_greedy_b2_mean_s": avg(s_sum, "dbns_greedy_b2"),
        "dbns_greedy_b2_mean_tpls": avg(tpls_sum, "dbns_greedy_b2"),
        "dbns_greedy_b2_recon_ok": recon_ok["dbns_greedy_b2"],
        "dbns_greedy_unr_add_reduction_pct": round(100.0 * (1.0 - (adds_sum["dbns_greedy_unr"] / n_scalars) / bin_avg_adds), 4),
        "dbns_greedy_unr_mean_adds": avg(adds_sum, "dbns_greedy_unr"),
        "dbns_greedy_unr_mean_dbls": avg(dbls_sum, "dbns_greedy_unr"),
        "dbns_greedy_unr_mean_m": avg(m_sum, "dbns_greedy_unr"),
        "dbns_greedy_unr_mean_meq": meq("dbns_greedy_unr"),
        "dbns_greedy_unr_mean_s": avg(s_sum, "dbns_greedy_unr"),
        "dbns_greedy_unr_mean_tpls": avg(tpls_sum, "dbns_greedy_unr"),
        "dbns_greedy_unr_recon_ok": recon_ok["dbns_greedy_unr"],
        "dbns_tree_b8_add_reduction_pct": round(100.0 * (1.0 - (adds_sum["dbns_tree_b8"] / n_scalars) / bin_avg_adds), 4),
        "dbns_tree_b8_max_adds": adds_max["dbns_tree_b8"],
        "dbns_tree_b8_mean_adds": avg(adds_sum, "dbns_tree_b8"),
        "dbns_tree_b8_mean_dbls": avg(dbls_sum, "dbns_tree_b8"),
        "dbns_tree_b8_mean_m": avg(m_sum, "dbns_tree_b8"),
        "dbns_tree_b8_mean_meq": meq("dbns_tree_b8"),
        "dbns_tree_b8_mean_s": avg(s_sum, "dbns_tree_b8"),
        "dbns_tree_b8_mean_tpls": avg(tpls_sum, "dbns_tree_b8"),
        "dbns_tree_b8_recon_ok": recon_ok["dbns_tree_b8"],
        "g_on_curve": g_on_curve,
        "g_order_ok": g_order_ok,
        "n_curve": n_curve,
        "n_scalars": n_scalars,
        "naf_mean_adds": avg(adds_sum, "naf"),
        "naf_mean_dbls": avg(dbls_sum, "naf"),
        "naf_mean_m": avg(m_sum, "naf"),
        "naf_mean_meq": meq("naf"),
        "naf_mean_s": avg(s_sum, "naf"),
        "naf_recon_ok": recon_ok["naf"],
        "tpl_formula_ok": tpl_formula_ok,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Verification & benchmark script for T-9069:
Constant-time 4-bit fixed-window vs. double-and-add-always scalar multiplication
on secp256k1 using Jacobian dbl-2009-l (a=0) and add-2007-bl.

Pure Python standard library only. Deterministic, timing-free ECDLP_RESULT_JSON
is emitted on the final line of stdout; wall-clock timing diagnostics are printed
only to stderr.
"""

import json
import random
import statistics
import sys
import time

# secp256k1 domain parameters (SEC 2 v2)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
A = 0
B = 7
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141

JAC_INF = (0, 1, 0)
SEED = 9069
NUM_LOW = 50
NUM_MED = 50
NUM_HIGH = 50
NUM_SCALARS = NUM_LOW + NUM_MED + NUM_HIGH
TIMING_ROUNDS = 5


def is_probable_prime(n: int) -> bool:
    """Deterministic Miller-Rabin with 20 small prime bases (exact well beyond 256 bits in practice)."""
    if n < 2:
        return False
    small_primes = (
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
        41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    )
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
    for a in small_primes[:20]:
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


def is_on_curve_affine(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (0 <= x < P) and (0 <= y < P) and ((y * y - (x * x * x + B)) % P == 0)


# ---------------------------------------------------------------------------
# Independent affine reference arithmetic (unreduced scalar multiplication)
# ---------------------------------------------------------------------------

def aff_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = ((y2 - y1) % P) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_scalar_mul_unreduced(k: int, pt):
    """Independent unreduced binary scalar multiplication in affine coordinates (no k %= N)."""
    if k < 0:
        raise ValueError("k must be non-negative")
    acc = None
    addend = pt
    kk = k
    while kk > 0:
        if kk & 1:
            acc = aff_add(acc, addend)
        addend = aff_add(addend, addend)
        kk >>= 1
    return acc


# ---------------------------------------------------------------------------
# Jacobian coordinate conversions & constant-time helpers
# ---------------------------------------------------------------------------

def aff_to_jac(pt):
    if pt is None:
        return JAC_INF
    return (pt[0], pt[1], 1)


def jac_to_aff(pt):
    x, y, z = pt
    if z == 0:
        return None
    z_inv = pow(z, -1, P)
    z_inv2 = (z_inv * z_inv) % P
    z_inv3 = (z_inv2 * z_inv) % P
    return ((x * z_inv2) % P, (y * z_inv3) % P)


def ct_select_point(p0, p1, bit: int):
    """Branchless bitwise select: returns p1 if bit == 1 else p0."""
    m = -bit
    im = ~m
    return (
        (p0[0] & im) | (p1[0] & m),
        (p0[1] & im) | (p1[1] & m),
        (p0[2] & im) | (p1[2] & m),
    )


def ct_table_lookup(table, nibble: int):
    """Branchless constant-time linear scan over all 16 table entries."""
    rx = 0
    ry = 0
    rz = 0
    for j in range(16):
        m = -(j == nibble)
        tx, ty, tz = table[j]
        rx |= tx & m
        ry |= ty & m
        rz |= tz & m
    return (rx, ry, rz)


# ---------------------------------------------------------------------------
# EFD Jacobian formulas: dbl-2009-l (a=0) and add-2007-bl (constant-time Z=0)
# ---------------------------------------------------------------------------

def jac_dbl_2009_l(pt):
    """
    EFD dbl-2009-l for short Weierstrass y^2 = x^3 + b (a = 0).
    Cost: 2M + 5S. Exception-free on secp256k1 (Z1 = 0 => Z3 = 0; Y1 != 0 for finite pts).
    """
    x1, y1, z1 = pt
    a_ = (x1 * x1) % P
    b_ = (y1 * y1) % P
    c_ = (b_ * b_) % P
    xb = x1 + b_
    d_ = (2 * (xb * xb - a_ - c_)) % P
    e_ = (3 * a_) % P
    f_ = (e_ * e_) % P
    x3 = (f_ - 2 * d_) % P
    y3 = (e_ * (d_ - x3) - 8 * c_) % P
    z3 = (2 * y1 * z1) % P
    return (x3, y3, z3)


def ct_jac_add_2007_bl(p1, p2):
    """
    EFD add-2007-bl with branchless constant-time handling of Z1 == 0 and Z2 == 0.
    Cost: 11M + 5S + branchless select.
    Caller invariant (proven for both DAA and 4-bit fixed-window on secp256k1 for
    0 <= k < N): finite operands never coincide (P != Q). Cancellation (P = -Q)
    naturally produces H = 0 => Z3 = 0 (point at infinity).
    """
    x1, y1, z1 = p1
    x2, y2, z2 = p2

    z1z1 = (z1 * z1) % P
    z2z2 = (z2 * z2) % P
    u1 = (x1 * z2z2) % P
    u2 = (x2 * z1z1) % P
    s1 = (y1 * z2 % P) * z2z2 % P
    s2 = (y2 * z1 % P) * z1z1 % P
    h = (u2 - u1) % P
    i = (2 * h) % P
    i = (i * i) % P
    j = (h * i) % P
    r = (2 * (s2 - s1)) % P
    v = (u1 * i) % P
    x3 = (r * r - j - 2 * v) % P
    y3 = (r * (v - x3) - 2 * s1 * j) % P
    z1z2 = z1 + z2
    z3 = ((z1z2 * z1z2 - z1z1 - z2z2) * h) % P

    # Branchless select for Z1 == 0 -> p2, then Z2 == 0 -> p1
    m1 = -(z1 == 0)
    im1 = ~m1
    rx = (x3 & im1) | (x2 & m1)
    ry = (y3 & im1) | (y2 & m1)
    rz = (z3 & im1) | (z2 & m1)

    m2 = -(z2 == 0)
    im2 = ~m2
    rx = (rx & im2) | (x1 & m2)
    ry = (ry & im2) | (y1 & m2)
    rz = (rz & im2) | (z1 & m2)

    return (rx, ry, rz)


# ---------------------------------------------------------------------------
# (a) Constant-time binary double-and-add-always (255 dbl + 255 add = 510 ops)
# ---------------------------------------------------------------------------

def scalar_mul_daa_ct(k: int, base_jac):
    """
    Constant-time MSB-first binary double-and-add-always for 256-bit scalar k in [0, N-1].
    Executes exactly 255 dbl-2009-l + 255 ct_jac_add_2007_bl = 510 EC ops unconditionally.
    """
    r = ct_select_point(JAC_INF, base_jac, (k >> 255) & 1)
    dbls = 0
    adds = 0
    for i in range(254, -1, -1):
        r = jac_dbl_2009_l(r)
        dbls += 1
        t = ct_jac_add_2007_bl(r, base_jac)
        adds += 1
        r = ct_select_point(r, t, (k >> i) & 1)
    return r, dbls, adds


def scalar_mul_daa_ct_fast(k: int, base_jac):
    """Identical algorithm without counter increments for pure wall-clock timing."""
    r = ct_select_point(JAC_INF, base_jac, (k >> 255) & 1)
    for i in range(254, -1, -1):
        r = jac_dbl_2009_l(r)
        t = ct_jac_add_2007_bl(r, base_jac)
        r = ct_select_point(r, t, (k >> i) & 1)
    return r


# ---------------------------------------------------------------------------
# (b) Constant-time 4-bit fixed-window (per-call precomp + 64 window adds)
# ---------------------------------------------------------------------------

def scalar_mul_fw4_ct(k: int, base_jac):
    """
    Constant-time 4-bit fixed-window scalar multiplication for 256-bit scalar k in [0, N-1].
    Includes per-call precomputation of 0P, 1P, ..., 15P (1 dbl + 13 adds = 14 EC ops),
    64 branchless 16-entry table lookups, 252 window doublings (63 * 4), and 64 fixed-count
    dummy-free window additions (total: 253 dbls + 77 adds = 330 EC ops).
    """
    # Precompute [0P, 1P, ..., 15P]
    table = [JAC_INF] * 16
    table[1] = base_jac
    table[2] = jac_dbl_2009_l(base_jac)
    pre_dbls = 1
    pre_adds = 0
    for j in range(3, 16):
        table[j] = ct_jac_add_2007_bl(table[j - 1], base_jac)
        pre_adds += 1

    # Top 4-bit window (bits 255..252): fixed-count window add into INF
    win_dbls = 0
    win_adds = 0
    w63 = (k >> 252) & 0xF
    acc = ct_jac_add_2007_bl(JAC_INF, ct_table_lookup(table, w63))
    win_adds += 1

    # Remaining 63 windows (bits 251..0): 4 doublings + 1 constant-time lookup + 1 add each
    for shift in range(248, -1, -4):
        acc = jac_dbl_2009_l(acc)
        acc = jac_dbl_2009_l(acc)
        acc = jac_dbl_2009_l(acc)
        acc = jac_dbl_2009_l(acc)
        win_dbls += 4
        w = (k >> shift) & 0xF
        acc = ct_jac_add_2007_bl(acc, ct_table_lookup(table, w))
        win_adds += 1

    return acc, pre_dbls, pre_adds, win_dbls, win_adds


def scalar_mul_fw4_ct_fast(k: int, base_jac):
    """Identical 4-bit fixed-window algorithm without counter increments for wall-clock timing."""
    table = [JAC_INF] * 16
    table[1] = base_jac
    table[2] = jac_dbl_2009_l(base_jac)
    for j in range(3, 16):
        table[j] = ct_jac_add_2007_bl(table[j - 1], base_jac)

    acc = ct_jac_add_2007_bl(JAC_INF, ct_table_lookup(table, (k >> 252) & 0xF))
    for shift in range(248, -1, -4):
        acc = jac_dbl_2009_l(acc)
        acc = jac_dbl_2009_l(acc)
        acc = jac_dbl_2009_l(acc)
        acc = jac_dbl_2009_l(acc)
        acc = ct_jac_add_2007_bl(acc, ct_table_lookup(table, (k >> shift) & 0xF))
    return acc


def scalar_mul_fw4_direct_fast(k: int, base_jac):
    """Diagnostic ablation: same 4-bit fixed-window using direct table[w] indexing (not CT lookup)."""
    table = [JAC_INF] * 16
    table[1] = base_jac
    table[2] = jac_dbl_2009_l(base_jac)
    for j in range(3, 16):
        table[j] = ct_jac_add_2007_bl(table[j - 1], base_jac)

    acc = ct_jac_add_2007_bl(JAC_INF, table[(k >> 252) & 0xF])
    for shift in range(248, -1, -4):
        acc = jac_dbl_2009_l(acc)
        acc = jac_dbl_2009_l(acc)
        acc = jac_dbl_2009_l(acc)
        acc = jac_dbl_2009_l(acc)
        acc = ct_jac_add_2007_bl(acc, table[(k >> shift) & 0xF])
    return acc


# ---------------------------------------------------------------------------
# Scalar generation (50 low-HW, 50 medium/uniform-HW, 50 high-HW)
# ---------------------------------------------------------------------------

def generate_scalars(seed: int):
    rng = random.Random(seed)
    seen = set()

    low_scalars = []
    while len(low_scalars) < NUM_LOW:
        hw = rng.randint(1, 24)
        bits = rng.sample(range(256), hw)
        k = 0
        for b in bits:
            k |= 1 << b
        if 1 <= k < N and k not in seen:
            seen.add(k)
            low_scalars.append(k)

    med_scalars = []
    while len(med_scalars) < NUM_MED:
        k = rng.randrange(1, N)
        if k not in seen:
            seen.add(k)
            med_scalars.append(k)

    high_scalars = []
    full_mask = (1 << 256) - 1
    while len(high_scalars) < NUM_HIGH:
        zeros = rng.randint(1, 24)
        # Ensure k < N by clearing at least one bit in 128..255 if needed; reject if >= N
        zero_bits = rng.sample(range(256), zeros)
        k = full_mask
        for b in zero_bits:
            k &= ~(1 << b)
        if 1 <= k < N and k not in seen:
            seen.add(k)
            high_scalars.append(k)

    return low_scalars, med_scalars, high_scalars


def main():
    t0_total = time.perf_counter()
    violations = 0

    # 1. Domain & curve certification (unreduced [N]G = O, [N-1]G = -G)
    p_prime = is_probable_prime(P)
    n_prime = is_probable_prime(N)
    g_aff = (GX, GY)
    g_jac = aff_to_jac(g_aff)
    g_on_curve = is_on_curve_affine(g_aff)
    neg_g_aff = (GX, (P - GY) % P)

    if not (p_prime and n_prime and g_on_curve):
        violations += 1

    # Unreduced [N]G = O and [N-1]G = -G in affine reference
    n_g_aff = aff_scalar_mul_unreduced(N, g_aff)
    nm1_g_aff = aff_scalar_mul_unreduced(N - 1, g_aff)
    unreduced_n_g_is_inf = (n_g_aff is None)
    unreduced_nm1_g_is_neg_g = (nm1_g_aff == neg_g_aff)
    if not (unreduced_n_g_is_inf and unreduced_nm1_g_is_neg_g):
        violations += 1

    # Also verify [N-1]G = -G under both constant-time Jacobian implementations
    nm1_daa_jac, _, _ = scalar_mul_daa_ct(N - 1, g_jac)
    nm1_fw4_jac, _, _, _, _ = scalar_mul_fw4_ct(N - 1, g_jac)
    nm1_ct_matches = (jac_to_aff(nm1_daa_jac) == neg_g_aff) and (jac_to_aff(nm1_fw4_jac) == neg_g_aff)
    if not nm1_ct_matches:
        violations += 1

    # Unit-test Jacobian edge cases (INF handling, cancellation, small multiples)
    edge_ok = True
    edge_ok &= (jac_to_aff(jac_dbl_2009_l(JAC_INF)) is None)
    edge_ok &= (jac_to_aff(ct_jac_add_2007_bl(JAC_INF, g_jac)) == g_aff)
    edge_ok &= (jac_to_aff(ct_jac_add_2007_bl(g_jac, JAC_INF)) == g_aff)
    edge_ok &= (jac_to_aff(ct_jac_add_2007_bl(JAC_INF, JAC_INF)) is None)
    edge_ok &= (jac_to_aff(ct_jac_add_2007_bl(g_jac, aff_to_jac(neg_g_aff))) is None)
    if not edge_ok:
        violations += 1

    # 2. Generate 150 seeded random 256-bit scalars
    low_scalars, med_scalars, high_scalars = generate_scalars(SEED)
    all_scalars = low_scalars + med_scalars + high_scalars
    hw_low = [k.bit_count() for k in low_scalars]
    hw_med = [k.bit_count() for k in med_scalars]
    hw_high = [k.bit_count() for k in high_scalars]

    # 3. Exact correctness & op-count verification across all 150 scalars
    daa_dbls_list = []
    daa_adds_list = []
    fw4_pre_dbls_list = []
    fw4_pre_adds_list = []
    fw4_win_dbls_list = []
    fw4_win_adds_list = []

    exact_daa_vs_fw4 = 0
    exact_vs_affine_ref = 0
    all_on_curve = 0

    for k in all_scalars:
        r_daa, d_dbl, d_add = scalar_mul_daa_ct(k, g_jac)
        r_fw4, p_dbl, p_add, w_dbl, w_add = scalar_mul_fw4_ct(k, g_jac)

        aff_daa = jac_to_aff(r_daa)
        aff_fw4 = jac_to_aff(r_fw4)
        aff_ref = aff_scalar_mul_unreduced(k, g_aff)

        if aff_daa == aff_fw4:
            exact_daa_vs_fw4 += 1
        else:
            violations += 1

        if aff_daa == aff_ref and aff_fw4 == aff_ref:
            exact_vs_affine_ref += 1
        else:
            violations += 1

        if is_on_curve_affine(aff_daa) and is_on_curve_affine(aff_fw4):
            all_on_curve += 1
        else:
            violations += 1

        daa_dbls_list.append(d_dbl)
        daa_adds_list.append(d_add)
        fw4_pre_dbls_list.append(p_dbl)
        fw4_pre_adds_list.append(p_add)
        fw4_win_dbls_list.append(w_dbl)
        fw4_win_adds_list.append(w_add)

    # Extra arbitrary-base-point spot check: P = [7]G on 10 scalars
    p7_aff = aff_scalar_mul_unreduced(7, g_aff)
    p7_jac = aff_to_jac(p7_aff)
    arb_base_matches = 0
    for k in all_scalars[:10]:
        a1 = jac_to_aff(scalar_mul_daa_ct_fast(k, p7_jac))
        a2 = jac_to_aff(scalar_mul_fw4_ct_fast(k, p7_jac))
        a3 = aff_scalar_mul_unreduced(k, p7_aff)
        if a1 == a2 == a3 and is_on_curve_affine(a1):
            arb_base_matches += 1
        else:
            violations += 1

    # Op-count summaries
    daa_dbl_min, daa_dbl_max = min(daa_dbls_list), max(daa_dbls_list)
    daa_add_min, daa_add_max = min(daa_adds_list), max(daa_adds_list)
    daa_tot_list = [d + a for d, a in zip(daa_dbls_list, daa_adds_list)]
    daa_tot_min, daa_tot_max = min(daa_tot_list), max(daa_tot_list)

    fw4_pre_dbl_min, fw4_pre_dbl_max = min(fw4_pre_dbls_list), max(fw4_pre_dbls_list)
    fw4_pre_add_min, fw4_pre_add_max = min(fw4_pre_adds_list), max(fw4_pre_adds_list)
    fw4_win_dbl_min, fw4_win_dbl_max = min(fw4_win_dbls_list), max(fw4_win_dbls_list)
    fw4_win_add_min, fw4_win_add_max = min(fw4_win_adds_list), max(fw4_win_adds_list)

    fw4_dbl_list = [pd + wd for pd, wd in zip(fw4_pre_dbls_list, fw4_win_dbls_list)]
    fw4_add_list = [pa + wa for pa, wa in zip(fw4_pre_adds_list, fw4_win_adds_list)]
    fw4_tot_list = [d + a for d, a in zip(fw4_dbl_list, fw4_add_list)]

    fw4_dbl_min, fw4_dbl_max = min(fw4_dbl_list), max(fw4_dbl_list)
    fw4_add_min, fw4_add_max = min(fw4_add_list), max(fw4_add_list)
    fw4_tot_min, fw4_tot_max = min(fw4_tot_list), max(fw4_tot_list)

    zero_op_variance = (
        daa_dbl_min == daa_dbl_max
        and daa_add_min == daa_add_max
        and fw4_dbl_min == fw4_dbl_max
        and fw4_add_min == fw4_add_max
    )
    if not zero_op_variance:
        violations += 1

    op_reduction_pct = round(100.0 * (daa_tot_min - fw4_tot_min) / daa_tot_min, 6)
    op_reduction_ge_34pct = op_reduction_pct >= 34.0

    # Exact algebraic field cost comparison (dbl-2009-l = 2M+5S = 7; add-2007-bl = 11M+5S = 16)
    daa_field_ms = daa_dbl_min * 7 + daa_add_min * 16
    fw4_field_ms = fw4_dbl_min * 7 + fw4_add_min * 16
    algebraic_field_speedup = round(daa_field_ms / fw4_field_ms, 6)

    # 4. Pure-Python wall-clock timing across TIMING_ROUNDS interleaved rounds (stderr only)
    # Warmup
    _ = scalar_mul_daa_ct_fast(all_scalars[0], g_jac)
    _ = scalar_mul_fw4_ct_fast(all_scalars[0], g_jac)
    _ = scalar_mul_fw4_direct_fast(all_scalars[0], g_jac)

    daa_times = []
    fw4_ct_times = []
    fw4_dir_times = []
    for rnd in range(TIMING_ROUNDS):
        # Alternate execution order across rounds to eliminate thermal/cache drift bias
        if rnd % 2 == 0:
            t0 = time.perf_counter()
            sink1 = 0
            for k in all_scalars:
                sink1 ^= scalar_mul_daa_ct_fast(k, g_jac)[0]
            t1 = time.perf_counter()
            sink2 = 0
            for k in all_scalars:
                sink2 ^= scalar_mul_fw4_ct_fast(k, g_jac)[0]
            t2 = time.perf_counter()
            sink3 = 0
            for k in all_scalars:
                sink3 ^= scalar_mul_fw4_direct_fast(k, g_jac)[0]
            t3 = time.perf_counter()
            daa_times.append(t1 - t0)
            fw4_ct_times.append(t2 - t1)
            fw4_dir_times.append(t3 - t2)
        else:
            t0 = time.perf_counter()
            sink2 = 0
            for k in all_scalars:
                sink2 ^= scalar_mul_fw4_ct_fast(k, g_jac)[0]
            t1 = time.perf_counter()
            sink1 = 0
            for k in all_scalars:
                sink1 ^= scalar_mul_daa_ct_fast(k, g_jac)[0]
            t2 = time.perf_counter()
            sink3 = 0
            for k in all_scalars:
                sink3 ^= scalar_mul_fw4_direct_fast(k, g_jac)[0]
            t3 = time.perf_counter()
            fw4_ct_times.append(t1 - t0)
            daa_times.append(t2 - t1)
            fw4_dir_times.append(t3 - t2)
        if sink1 == -1 or sink2 == -1 or sink3 == -1:
            violations += 1

    # Per-bucket timing breakdown (single pass for diagnostics)
    bucket_info = []
    for label, bucket in (("low", low_scalars), ("medium", med_scalars), ("high", high_scalars)):
        tb0 = time.perf_counter()
        for k in bucket:
            scalar_mul_daa_ct_fast(k, g_jac)
        tb1 = time.perf_counter()
        for k in bucket:
            scalar_mul_fw4_ct_fast(k, g_jac)
        tb2 = time.perf_counter()
        bucket_info.append((label, tb1 - tb0, tb2 - tb1, (tb1 - tb0) / (tb2 - tb1)))

    med_daa = statistics.median(daa_times)
    med_fw4_ct = statistics.median(fw4_ct_times)
    med_fw4_dir = statistics.median(fw4_dir_times)
    ratios_ct = [d / f for d, f in zip(daa_times, fw4_ct_times)]
    ratios_dir = [d / f for d, f in zip(daa_times, fw4_dir_times)]
    med_speedup_ct = statistics.median(ratios_ct)
    med_speedup_dir = statistics.median(ratios_dir)

    total_elapsed = time.perf_counter() - t0_total

    # Emit wall-clock timing diagnostics ONLY to stderr (never in ECDLP_RESULT_JSON)
    print(f"[T-9069 timing] rounds={TIMING_ROUNDS}, scalars/round={NUM_SCALARS}", file=sys.stderr)
    print(
        f"[T-9069 timing] DAA median={med_daa*1000:.2f} ms "
        f"(all: {[round(x*1000, 2) for x in daa_times]})",
        file=sys.stderr,
    )
    print(
        f"[T-9069 timing] FW4-CT (16-scan lookup) median={med_fw4_ct*1000:.2f} ms "
        f"(all: {[round(x*1000, 2) for x in fw4_ct_times]})",
        file=sys.stderr,
    )
    print(
        f"[T-9069 timing] FW4-CT speedup median={med_speedup_ct:.4f}x "
        f"(min={min(ratios_ct):.4f}x, max={max(ratios_ct):.4f}x, "
        f"ratio-of-medians={med_daa/med_fw4_ct:.4f}x)",
        file=sys.stderr,
    )
    print(
        f"[T-9069 timing] FW4-direct (ablation, indexed lookup) median={med_fw4_dir*1000:.2f} ms, "
        f"speedup median={med_speedup_dir:.4f}x",
        file=sys.stderr,
    )
    for label, dt_d, dt_f, sp in bucket_info:
        print(
            f"[T-9069 bucket {label:6s}] DAA={dt_d*1000:.2f} ms, FW4-CT={dt_f*1000:.2f} ms, "
            f"speedup={sp:.4f}x",
            file=sys.stderr,
        )
    print(f"[T-9069 timing] total script wall time={total_elapsed:.3f} s", file=sys.stderr)

    # Strictly deterministic, flat, timing-free JSON output on stdout
    results = {
        "seed": SEED,
        "num_scalars": NUM_SCALARS,
        "num_low_hw": NUM_LOW,
        "num_med_hw": NUM_MED,
        "num_high_hw": NUM_HIGH,
        "hw_low_min": min(hw_low),
        "hw_low_max": max(hw_low),
        "hw_med_min": min(hw_med),
        "hw_med_max": max(hw_med),
        "hw_high_min": min(hw_high),
        "hw_high_max": max(hw_high),
        "p_probable_prime": p_prime,
        "n_probable_prime": n_prime,
        "g_on_curve": g_on_curve,
        "unreduced_n_g_is_inf": unreduced_n_g_is_inf,
        "unreduced_nm1_g_is_neg_g": unreduced_nm1_g_is_neg_g,
        "nm1_ct_matches": nm1_ct_matches,
        "jacobian_edge_cases_ok": edge_ok,
        "exact_daa_vs_fw4_matches": exact_daa_vs_fw4,
        "exact_vs_affine_ref_matches": exact_vs_affine_ref,
        "all_outputs_on_curve": all_on_curve,
        "arb_base_p7_matches": arb_base_matches,
        "daa_dbl_min": daa_dbl_min,
        "daa_dbl_max": daa_dbl_max,
        "daa_add_min": daa_add_min,
        "daa_add_max": daa_add_max,
        "daa_total_ops_min": daa_tot_min,
        "daa_total_ops_max": daa_tot_max,
        "fw4_precomp_dbl_min": fw4_pre_dbl_min,
        "fw4_precomp_dbl_max": fw4_pre_dbl_max,
        "fw4_precomp_add_min": fw4_pre_add_min,
        "fw4_precomp_add_max": fw4_pre_add_max,
        "fw4_window_dbl_min": fw4_win_dbl_min,
        "fw4_window_dbl_max": fw4_win_dbl_max,
        "fw4_window_add_min": fw4_win_add_min,
        "fw4_window_add_max": fw4_win_add_max,
        "fw4_total_dbl_min": fw4_dbl_min,
        "fw4_total_dbl_max": fw4_dbl_max,
        "fw4_total_add_min": fw4_add_min,
        "fw4_total_add_max": fw4_add_max,
        "fw4_total_ops_min": fw4_tot_min,
        "fw4_total_ops_max": fw4_tot_max,
        "zero_op_variance": zero_op_variance,
        "op_reduction_pct": op_reduction_pct,
        "op_reduction_ge_34pct": op_reduction_ge_34pct,
        "daa_field_ms_per_scalar": daa_field_ms,
        "fw4_field_ms_per_scalar": fw4_field_ms,
        "algebraic_field_speedup": algebraic_field_speedup,
        "violations": violations,
        "computation_ok": (
            violations == 0
            and exact_daa_vs_fw4 == NUM_SCALARS
            and exact_vs_affine_ref == NUM_SCALARS
            and zero_op_variance
            and op_reduction_ge_34pct
        ),
    }

    print("ECDLP_RESULT_JSON: " + json.dumps(results, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()

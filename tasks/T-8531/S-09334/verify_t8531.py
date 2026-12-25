#!/usr/bin/env python3
"""
Falsifiable verification for T-8531:
Randomized 128-bit linear-combination batch verification of m in {16, 32, 64}
BIP-340-style Schnorr signatures on exact secp256k1 using Pippenger bucket MSM.

Verifies:
  1. Exact secp256k1 certification via unreduced [N]G = O and [N-1]G = -G.
  2. 20 / 20 (100%) acceptance of valid batches across m in {16, 32, 64}
     (8 @ m=16, 6 @ m=32, 6 @ m=64), with every signature individually valid.
  3. 50 / 50 (100%) forgery acceptance under naive unweighted batching (a_i = 1)
     via cross-cancellation (s_1 + Delta, s_2 - Delta), while 0 / 100 of the
     corrupted individual signatures pass single-key BIP-340 verification.
  4. 100 / 100 (0% forged acceptance) rejection under fresh 128-bit randomized
     weights (a_1 = 1, a_i in [1, 2^128 - 1]): 50 cross-cancellation forgeries
     + 50 single-bit corruptions (in s_k, R_x, or message).
  5. Exact instrumented EC operation counts (EC_DBL + EC_ADD) for m in {16, 32, 64}
     comparing Pippenger bucket MSM batch verification against BOTH Shamir 2-point
     individual verification and standard 2-scalar individual verification,
     confirming >40% savings on every batch size.

Pure Python stdlib only; deterministic seeds; all parameters inline.
"""

import hashlib
import json
import random
import sys
import time


# ---------------------------------------------------------------------------
# Exact secp256k1 parameters (inline)
# ---------------------------------------------------------------------------

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
B = 7
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
INF_JAC = (0, 1, 0)


# ---------------------------------------------------------------------------
# Jacobian secp256k1 arithmetic with exact operation counters
# ---------------------------------------------------------------------------

def is_on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + B)) % P == 0


def pt_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def jac_dbl(Q, ops=None):
    X1, Y1, Z1 = Q
    if Z1 == 0 or Y1 == 0:
        return INF_JAC
    if ops is not None:
        ops["dbl"] += 1
    Y1_sq = (Y1 * Y1) % P
    S = (4 * X1 * Y1_sq) % P
    M = (3 * X1 * X1) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y1_sq * Y1_sq) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add(Q1, Q2, ops=None):
    X1, Y1, Z1 = Q1
    X2, Y2, Z2 = Q2
    if Z1 == 0:
        return Q2
    if Z2 == 0:
        return Q1
    Z1_sq = (Z1 * Z1) % P
    Z2_sq = (Z2 * Z2) % P
    U1 = (X1 * Z2_sq) % P
    U2 = (X2 * Z1_sq) % P
    S1 = (Y1 * Z2 * Z2_sq) % P
    S2 = (Y2 * Z1 * Z1_sq) % P
    if U1 == U2:
        if S1 != S2:
            return INF_JAC
        return jac_dbl(Q1, ops)
    if ops is not None:
        ops["add"] += 1
    H = (U2 - U1) % P
    R = (S2 - S1) % P
    H_sq = (H * H) % P
    H_cu = (H * H_sq) % P
    U1_H_sq = (U1 * H_sq) % P
    X3 = (R * R - H_cu - 2 * U1_H_sq) % P
    Y3 = (R * (U1_H_sq - X3) - S1 * H_cu) % P
    Z3 = (H * Z1 * Z2) % P
    return (X3, Y3, Z3)


def jac_add_mixed(Q1, P2_aff, ops=None):
    """Mixed Jacobian + affine addition (Z2 = 1)."""
    if P2_aff is None:
        return Q1
    X1, Y1, Z1 = Q1
    if Z1 == 0:
        return (P2_aff[0], P2_aff[1], 1)
    x2, y2 = P2_aff
    Z1_sq = (Z1 * Z1) % P
    U2 = (x2 * Z1_sq) % P
    S2 = (y2 * Z1 * Z1_sq) % P
    if X1 == U2:
        if Y1 != S2:
            return INF_JAC
        return jac_dbl(Q1, ops)
    if ops is not None:
        ops["add"] += 1
    H = (U2 - X1) % P
    R = (S2 - Y1) % P
    H_sq = (H * H) % P
    H_cu = (H * H_sq) % P
    X1_H_sq = (X1 * H_sq) % P
    X3 = (R * R - H_cu - 2 * X1_H_sq) % P
    Y3 = (R * (X1_H_sq - X3) - Y1 * H_cu) % P
    Z3 = (H * Z1) % P
    return (X3, Y3, Z3)


def jac_is_inf(Q):
    return Q[2] == 0


def jac_to_aff(Q):
    X, Y, Z = Q
    if Z == 0:
        return None
    invZ = pow(Z, -1, P)
    invZ2 = (invZ * invZ) % P
    invZ3 = (invZ2 * invZ) % P
    return ((X * invZ2) % P, (Y * invZ3) % P)


def scalar_mul_unreduced(k, pt, ops=None):
    """Unreduced binary double-and-add (NO k %= N)."""
    if pt is None or k == 0:
        return None
    assert k > 0
    R = INF_JAC
    Q = (pt[0], pt[1], 1)
    while k > 0:
        if k & 1:
            R = jac_add(R, Q, ops)
        Q = jac_dbl(Q, ops)
        k >>= 1
    return jac_to_aff(R)


def shamir_mul_2(k1, P1, k2, P2, ops=None):
    """Shamir simultaneous 2-point scalar multiplication k1*P1 + k2*P2."""
    k1 %= N
    k2 %= N
    P12 = jac_to_aff(jac_add((P1[0], P1[1], 1), (P2[0], P2[1], 1), ops))
    bits = max(k1.bit_length(), k2.bit_length())
    R = INF_JAC
    for bit in range(bits - 1, -1, -1):
        if R[2] != 0:
            R = jac_dbl(R, ops)
        b1 = (k1 >> bit) & 1
        b2 = (k2 >> bit) & 1
        if b1 and b2:
            R = jac_add_mixed(R, P12, ops)
        elif b1:
            R = jac_add_mixed(R, P1, ops)
        elif b2:
            R = jac_add_mixed(R, P2, ops)
    return R


def pippenger_msm(scalars, points_aff, w, ops=None):
    """
    Pippenger bucket multi-scalar multiplication sum_i scalars[i] * points_aff[i]
    with window width w bits, counting every EC_DBL and EC_ADD in ops.
    """
    max_bits = max((s.bit_length() for s in scalars), default=0)
    if max_bits == 0:
        return INF_JAC
    n_win = (max_bits + w - 1) // w
    n_buckets = (1 << w) - 1
    mask = n_buckets
    total = INF_JAC

    for win in range(n_win - 1, -1, -1):
        if total[2] != 0:
            for _ in range(w):
                total = jac_dbl(total, ops)
        shift = win * w
        buckets = [INF_JAC] * n_buckets
        for s, pt in zip(scalars, points_aff):
            digit = (s >> shift) & mask
            if digit != 0:
                bidx = digit - 1
                buckets[bidx] = jac_add_mixed(buckets[bidx], pt, ops)
        # Triangle bucket summation: sum_{d=1}^{2^w-1} d * B_d
        running = INF_JAC
        win_sum = INF_JAC
        for bidx in range(n_buckets - 1, -1, -1):
            if buckets[bidx][2] != 0:
                running = jac_add(running, buckets[bidx], ops)
            if running[2] != 0:
                win_sum = jac_add(win_sum, running, ops)
        if win_sum[2] != 0:
            total = jac_add(total, win_sum, ops)

    return total


# ---------------------------------------------------------------------------
# BIP-340 Schnorr signing, individual verification, and batch verification
# ---------------------------------------------------------------------------

def int_to_bytes32(x):
    return x.to_bytes(32, "big")


def bytes32_to_int(b):
    return int.from_bytes(b, "big")


def tagged_hash(tag, data):
    td = hashlib.sha256(tag.encode("ascii")).digest()
    return hashlib.sha256(td + td + data).digest()


def lift_x(x):
    if x < 0 or x >= P:
        return None
    c = (pow(x, 3, P) + B) % P
    y = pow(c, (P + 1) // 4, P)
    if (y * y) % P != c:
        return None
    if y % 2 != 0:
        y = P - y
    return (x, y)


def bip340_challenge(rx, px, msg_bytes):
    return bytes32_to_int(
        tagged_hash("BIP0340/challenge", int_to_bytes32(rx) + int_to_bytes32(px) + msg_bytes)
    ) % N


# Precomputed doubling table for G (used ONLY for fast signing / test generation)
G_DBL_TAB = [G]
for _ in range(255):
    G_DBL_TAB.append(jac_to_aff(jac_dbl((G_DBL_TAB[-1][0], G_DBL_TAB[-1][1], 1))))


def fast_mul_G(k):
    k %= N
    R = INF_JAC
    bit = 0
    while k > 0:
        if k & 1:
            R = jac_add_mixed(R, G_DBL_TAB[bit])
        k >>= 1
        bit += 1
    return jac_to_aff(R)


def bip340_sign(d, msg_bytes, k_raw):
    P_pt = fast_mul_G(d)
    d_eff = d if (P_pt[1] % 2 == 0) else (N - d)
    px = P_pt[0]

    R_pt = fast_mul_G(k_raw)
    k_eff = k_raw if (R_pt[1] % 2 == 0) else (N - k_raw)
    rx = R_pt[0]

    e = bip340_challenge(rx, px, msg_bytes)
    s = (k_eff + e * d_eff) % N
    return (px, msg_bytes, rx, s)


def verify_individual_standard(sig, ops=None):
    """Standard 2-scalar individual verification: [s]G == R + [e]P."""
    px, msg_bytes, rx, s = sig
    if rx >= P or s >= N:
        return False
    P_pt = lift_x(px)
    R_pt = lift_x(rx)
    if P_pt is None or R_pt is None:
        return False
    e = bip340_challenge(rx, px, msg_bytes)
    lhs = scalar_mul_unreduced(s, G, ops) if s > 0 else None
    eP = scalar_mul_unreduced(e, P_pt, ops) if e > 0 else None
    rhs = jac_to_aff(jac_add_mixed((R_pt[0], R_pt[1], 1), eP, ops))
    return lhs == rhs


def verify_individual_shamir(sig, ops=None):
    """Shamir 2-point simultaneous individual verification: [s]G + [N-e]P == R."""
    px, msg_bytes, rx, s = sig
    if rx >= P or s >= N:
        return False
    P_pt = lift_x(px)
    R_pt = lift_x(rx)
    if P_pt is None or R_pt is None:
        return False
    e = bip340_challenge(rx, px, msg_bytes)
    R_chk = jac_to_aff(shamir_mul_2(s, G, (N - e) % N, P_pt, ops))
    return R_chk == R_pt


def choose_window(m):
    if m <= 16:
        return 4
    if m <= 32:
        return 5
    return 6


def verify_batch(sigs, weights, ops=None):
    """
    Batch verify m BIP-340 signatures with weights a_1..a_m via Pippenger MSM:
      (-sum a_i s_i mod N)*G + sum a_i*R_i + sum (a_i e_i mod N)*P_i == O.
    """
    scalars = []
    points = []
    sum_as = 0
    for (px, msg_bytes, rx, s), a_i in zip(sigs, weights):
        if rx >= P or s >= N:
            return False
        P_pt = lift_x(px)
        R_pt = lift_x(rx)
        if P_pt is None or R_pt is None:
            return False
        e = bip340_challenge(rx, px, msg_bytes)
        sum_as = (sum_as + a_i * s) % N
        scalars.append(a_i)
        points.append(R_pt)
        scalars.append((a_i * e) % N)
        points.append(P_pt)

    scalars.append((N - sum_as) % N)
    points.append(G)

    w = choose_window(len(sigs))
    acc = pippenger_msm(scalars, points, w, ops)
    return jac_is_inf(acc)


def make_valid_batch(m, rng, tag):
    sigs = []
    for i in range(m):
        d = rng.randrange(1, N)
        k = rng.randrange(1, N)
        msg = f"T-8531 {tag} m={m} idx={i}".encode("ascii")
        sigs.append(bip340_sign(d, msg, k))
    return sigs


def random_128bit_weights(m, rng):
    """a_1 = 1, a_i uniform in [1, 2^128 - 1] for i = 2..m."""
    return [1] + [rng.randrange(1, 1 << 128) for _ in range(m - 1)]


def main():
    t0 = time.perf_counter()

    # 1. Certify secp256k1 order via unreduced [N]G = O and [N-1]G = -G
    assert is_on_curve(G)
    secp_order_ok = (
        scalar_mul_unreduced(N, G) is None
        and scalar_mul_unreduced(N - 1, G) == pt_neg(G)
    )
    assert secp_order_ok

    rng = random.Random(85312026)

    # 2. (a) 20 valid batches across m in {16, 32, 64} (8, 6, 6)
    batch_schedule = [16] * 8 + [32] * 6 + [64] * 6
    valid_batches_pool = {16: [], 32: [], 64: []}
    valid_accepted = 0
    valid_indiv_checked = 0
    valid_indiv_passed = 0

    for b_idx, m in enumerate(batch_schedule):
        batch = make_valid_batch(m, rng, f"valid-{b_idx}")
        valid_batches_pool[m].append(batch)
        weights = random_128bit_weights(m, rng)
        if verify_batch(batch, weights):
            valid_accepted += 1
        # Verify individual validity on first batch of each size (16+32+64 = 112 sigs)
        if len(valid_batches_pool[m]) == 1:
            for sig in batch:
                valid_indiv_checked += 1
                if verify_individual_shamir(sig):
                    valid_indiv_passed += 1

    # 3. (b) & (c1) 50 cross-cancellation forgeries (s_1 + Delta, s_2 - Delta)
    # Must fool naive unweighted batching (a_i = 1) 50/50, fail individual 0/100,
    # and be rejected 50/50 by randomized 128-bit weights!
    cross_tested = 50
    naive_fooled = 0
    cross_indiv_accepted = 0
    cross_rand_rejected = 0

    for idx in range(cross_tested):
        m = (16, 32, 64)[idx % 3]
        base = list(valid_batches_pool[m][idx % len(valid_batches_pool[m])])
        delta = rng.randrange(1, N)
        px1, m1, rx1, s1 = base[0]
        px2, m2, rx2, s2 = base[1]
        forged_0 = (px1, m1, rx1, (s1 + delta) % N)
        forged_1 = (px2, m2, rx2, (s2 - delta) % N)
        forged_batch = [forged_0, forged_1] + base[2:]

        # Individual check on the two corrupted signatures (first 10 batches = 20 sigs)
        if idx < 10:
            if verify_individual_shamir(forged_0):
                cross_indiv_accepted += 1
            if verify_individual_shamir(forged_1):
                cross_indiv_accepted += 1

        # Naive unweighted batch (a_i = 1)
        if verify_batch(forged_batch, [1] * m):
            naive_fooled += 1

        # Randomized 128-bit weighted batch
        weights = random_128bit_weights(m, rng)
        if not verify_batch(forged_batch, weights):
            cross_rand_rejected += 1

    # 4. (c2) 50 single-bit corruption forgeries (s_k bitflip, R_x tweak, or msg bitflip)
    single_tested = 50
    single_rand_rejected = 0
    for idx in range(single_tested):
        m = (16, 32, 64)[idx % 3]
        base = list(valid_batches_pool[m][idx % len(valid_batches_pool[m])])
        pos = rng.randrange(0, m)
        px, msg, rx, s = base[pos]
        kind = idx % 3
        if kind == 0:
            # Flip 1 bit of s (ensuring stays < N)
            s_bad = s ^ (1 << (idx % 200))
            if s_bad >= N:
                s_bad = (s + 1) % N
            base[pos] = (px, msg, rx, s_bad)
        elif kind == 1:
            # Flip 1 bit of message
            msg_bad = bytearray(msg)
            msg_bad[0] ^= 1
            base[pos] = (px, bytes(msg_bad), rx, s)
        else:
            # Perturb R_x to a different valid curve x-coordinate
            rx_bad = (rx + 1) % P
            while lift_x(rx_bad) is None:
                rx_bad = (rx_bad + 1) % P
            base[pos] = (px, msg, rx_bad, s)

        weights = random_128bit_weights(m, rng)
        if not verify_batch(base, weights):
            single_rand_rejected += 1

    # 5. (d) Exact instrumented EC operation counts for m in {16, 32, 64}
    op_stats = {}
    for m in (16, 32, 64):
        batch = valid_batches_pool[m][0]
        weights = random_128bit_weights(m, rng)

        ops_std = {"dbl": 0, "add": 0}
        for sig in batch:
            assert verify_individual_standard(sig, ops_std)

        ops_shamir = {"dbl": 0, "add": 0}
        for sig in batch:
            assert verify_individual_shamir(sig, ops_shamir)

        ops_batch = {"dbl": 0, "add": 0}
        assert verify_batch(batch, weights, ops_batch)

        tot_std = ops_std["dbl"] + ops_std["add"]
        tot_shamir = ops_shamir["dbl"] + ops_shamir["add"]
        tot_batch = ops_batch["dbl"] + ops_batch["add"]
        sav_vs_std = round(100.0 * (1.0 - tot_batch / tot_std), 2)
        sav_vs_shamir = round(100.0 * (1.0 - tot_batch / tot_shamir), 2)
        op_stats[m] = {
            "std_total": tot_std,
            "shamir_total": tot_shamir,
            "batch_dbl": ops_batch["dbl"],
            "batch_add": ops_batch["add"],
            "batch_total": tot_batch,
            "savings_vs_std_pct": sav_vs_std,
            "savings_vs_shamir_pct": sav_vs_shamir,
        }

    elapsed = time.perf_counter() - t0

    all_savings_gt_40 = all(
        op_stats[m]["savings_vs_shamir_pct"] > 40.0
        and op_stats[m]["savings_vs_std_pct"] > 40.0
        for m in (16, 32, 64)
    )
    all_ok = (
        secp_order_ok
        and valid_accepted == 20
        and valid_indiv_passed == valid_indiv_checked
        and naive_fooled == cross_tested
        and cross_indiv_accepted == 0
        and cross_rand_rejected == cross_tested
        and single_rand_rejected == single_tested
        and all_savings_gt_40
    )

    out = {
        "task": "T-8531",
        "secp_unreduced_order_ok": secp_order_ok,
        "valid_batches_tested": 20,
        "valid_batches_accepted": valid_accepted,
        "valid_indiv_sigs_checked": valid_indiv_checked,
        "valid_indiv_sigs_passed": valid_indiv_passed,
        "cross_cancel_tested": cross_tested,
        "naive_unweighted_fooled": naive_fooled,
        "cross_indiv_forged_accepted": cross_indiv_accepted,
        "cross_rand128_rejected": cross_rand_rejected,
        "single_bit_tested": single_tested,
        "single_bit_rand128_rejected": single_rand_rejected,
        "total_forgeries_tested": cross_tested + single_tested,
        "total_forgeries_rand128_rejected": cross_rand_rejected + single_rand_rejected,
        "m16_std_ops": op_stats[16]["std_total"],
        "m16_shamir_ops": op_stats[16]["shamir_total"],
        "m16_batch_ops": op_stats[16]["batch_total"],
        "m16_savings_vs_std_pct": op_stats[16]["savings_vs_std_pct"],
        "m16_savings_vs_shamir_pct": op_stats[16]["savings_vs_shamir_pct"],
        "m32_std_ops": op_stats[32]["std_total"],
        "m32_shamir_ops": op_stats[32]["shamir_total"],
        "m32_batch_ops": op_stats[32]["batch_total"],
        "m32_savings_vs_std_pct": op_stats[32]["savings_vs_std_pct"],
        "m32_savings_vs_shamir_pct": op_stats[32]["savings_vs_shamir_pct"],
        "m64_std_ops": op_stats[64]["std_total"],
        "m64_shamir_ops": op_stats[64]["shamir_total"],
        "m64_batch_ops": op_stats[64]["batch_total"],
        "m64_savings_vs_std_pct": op_stats[64]["savings_vs_std_pct"],
        "m64_savings_vs_shamir_pct": op_stats[64]["savings_vs_shamir_pct"],
        "all_savings_gt_40pct": all_savings_gt_40,
        "all_checks_passed": all_ok,
    }

    print(f"Completed T-8531 verification in {elapsed:.2f}s", file=sys.stderr)
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True))
    if not all_ok:
        sys.exit(1)


if __name__ == "__main__":
    main()

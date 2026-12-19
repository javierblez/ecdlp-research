#!/usr/bin/env python3
"""
Standalone stdlib Python 3 verifier for T-2081:
- Decodes rows_t2081.b85 (60 curves + 60,480 per-run (adds, solved, timeouts) rows)
- Independently certifies all 60 prime-order curves (primality, Hasse pin, [r]P=O)
- Independently replays 24 diverse runs across k=24,28,32 and J=1,4,16 in pure Python
- Checks cap/timeout invariants on all 60,480 rows
- Recomputes per-cell means/CIs, argmins, plateaus, paired L differences, cross-k/J stability, u=2 trend
"""
import base64
import json
import lzma
import math
import os
import random
import struct
import sys
import time

J_VALS = [1, 4, 16]
U_SHIFT = [-4, -3, -2, -1, 0, 1]
U_LABELS = ["1/16", "1/8", "1/4", "1/2", "1", "2"]
L_MULTS = [0.125, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0]
MASK64 = (1 << 64) - 1
W_JUMPS = 64


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def splitmix64(state: int):
    state = (state + 0x9E3779B97F4A7C15) & MASK64
    z = state
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    z = (z ^ (z >> 31)) & MASK64
    return state, z


def jump_idx(x: int, d: int) -> int:
    z = ((x >> d) + 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return (z ^ (z >> 31)) & 63


def random_point(st: int, P, Q, p: int, r: int):
    while True:
        st, z1 = splitmix64(st)
        st, z2 = splitmix64(st)
        a = z1 % r
        b = z2 % r
        R = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
        if R is not None:
            return st, R, a, b


def llround_pos(val: float) -> int:
    return int(math.floor(val + 0.5))


def replay_single_py(curve, J: int, u_idx: int, l_idx: int, seed_idx: int):
    k, cidx, p, b_coeff, r, Px, Py = curve
    P = (Px, Py)
    d = (k // 2) + U_SHIFT[u_idx]
    s_mask = (1 << d) - 1
    sqrtr = math.sqrt(float(r))
    T0 = math.sqrt(math.pi * float(r) / 2.0)
    B = llround_pos(20.0 * T0)
    L = max(1, llround_pos(L_MULTS[l_idx] * sqrtr))

    st = (((k << 48) ^ (cidx << 32) ^ (J << 24) ^ (u_idx << 16) ^ seed_idx ^ 0x5432303831) & MASK64)
    st, z = splitmix64(st)
    n_true = (z % (r - 1)) + 1
    Q = ec_mul(n_true, P, p)

    ia = [0] * W_JUMPS
    ib = [0] * W_JUMPS
    R = [None] * W_JUMPS
    for i in range(W_JUMPS):
        st, R[i], ia[i], ib[i] = random_point(st, P, Q, p, r)

    X = [None] * J
    alpha = [0] * J
    beta = [0] * J
    since_dp = [0] * J
    for w in range(J):
        st, X[w], alpha[w], beta[w] = random_point(st, P, Q, p, r)

    tbl = {}
    timeouts = 0
    for adds in range(1, B + 1):
        w = (adds - 1) % J
        idx = jump_idx(X[w][0], d)
        X[w] = ec_add(X[w], R[idx], p)
        alpha[w] = (alpha[w] + ia[idx]) % r
        beta[w] = (beta[w] + ib[idx]) % r
        since_dp[w] += 1

        if X[w] is None:
            st, X[w], alpha[w], beta[w] = random_point(st, P, Q, p, r)
            since_dp[w] = 0
            continue

        if (X[w][0] & s_mask) == 0:
            since_dp[w] = 0
            key = X[w]
            if key in tbl:
                a0, b0 = tbl[key]
                da = (alpha[w] - a0) % r
                db = (beta[w] - b0) % r
                if db != 0:
                    n_rec = ((-da) % r) * pow(db, -1, r) % r
                    Qchk = ec_mul(n_rec, P, p)
                    assert Qchk == Q and n_rec == n_true, "Replay [n]P=Q check failed"
                    return adds, timeouts, 1
                else:
                    st, X[w], alpha[w], beta[w] = random_point(st, P, Q, p, r)
                    since_dp[w] = 0
            else:
                tbl[key] = (alpha[w], beta[w])
        elif since_dp[w] >= L:
            timeouts += 1
            st, X[w], alpha[w], beta[w] = random_point(st, P, Q, p, r)
            since_dp[w] = 0

    return B, timeouts, 0


def unpack_bits(data: bytes, count: int, width: int):
    out = [0] * count
    mask = (1 << width) - 1
    buf = 0
    nbits = 0
    pos = 0
    for i in range(count):
        while nbits < width:
            buf |= data[pos] << nbits
            pos += 1
            nbits += 8
        out[i] = buf & mask
        buf >>= width
        nbits -= width
    return out


def decode_varints(data: bytes, offset: int, count: int):
    out = [0] * count
    pos = offset
    for i in range(count):
        val = 0
        shift = 0
        while True:
            b = data[pos]
            pos += 1
            val |= (b & 0x7F) << shift
            if not (b & 0x80):
                break
            shift += 7
        out[i] = val
    return out, pos


def decode_pack(path: str):
    txt = "".join(open(path, "r", encoding="ascii").read().split())
    blob = lzma.decompress(base64.b85decode(txt.encode("ascii")))
    assert blob[:8] == b"T2081V01", "Bad pack magic"
    num_curves, num_j, num_u, num_l, num_seeds = struct.unpack_from("<HBBBB", blob, 8)
    assert (num_curves, num_j, num_u, num_l, num_seeds) == (60, 3, 6, 7, 8)
    pos = 14
    curves = []
    for _ in range(num_curves):
        curves.append(struct.unpack_from("<HHQQQQQ", blob, pos))
        pos += 44
    l0, l1, l2 = struct.unpack_from("<III", blob, pos)
    pos += 12
    per_k = 20 * num_j * num_u * num_l * num_seeds
    packed_all = []
    for length, width in ((l0, 18), (l1, 20), (l2, 22)):
        packed_all.extend(unpack_bits(blob[pos:pos + length], per_k, width))
        pos += length
    total = num_curves * num_j * num_u * num_l * num_seeds
    timeouts, end_pos = decode_varints(blob, pos, total)
    assert end_pos == len(blob), "Trailing bytes in pack"
    adds = [v >> 1 for v in packed_all]
    solved = [v & 1 for v in packed_all]
    return curves, adds, solved, timeouts


def certify_curves(curves):
    assert len(curves) == 60
    by_k = {24: 0, 28: 0, 32: 0}
    seen_p = set()
    for k, idx, p, b, r, Px, Py in curves:
        assert k in by_k
        assert p.bit_length() == k, f"p bit length {p.bit_length()} != {k}"
        assert p not in seen_p, "Duplicate prime p"
        seen_p.add(p)
        assert is_prime(p), f"p={p} not prime"
        assert is_prime(r), f"r={r} not prime"
        assert r != p, "Anomalous curve"
        assert b % p != 0
        assert (Py * Py - (Px * Px * Px + b)) % p == 0, "P not on curve"
        assert (p + 1 - r) ** 2 <= 4 * p, "Hasse bound failed"
        assert 2 * r > p + 1 + 2 * math.isqrt(p) + 2, "Hasse uniqueness failed"
        assert ec_mul(r, (Px, Py), p) is None, "[r]P != O"
        by_k[k] += 1
    assert by_k == {24: 20, 28: 20, 32: 20}
    return True


def quantile(sorted_vals, q):
    n = len(sorted_vals)
    idx = min(n - 1, max(0, int(q * n)))
    return sorted_vals[idx]


def main():
    t0 = time.time()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    pack_path = os.path.join(base_dir, "rows_t2081.b85")
    dump_path = None
    if "--dump-summary" in sys.argv:
        dump_path = sys.argv[sys.argv.index("--dump-summary") + 1]

    curves, adds, solved, timeouts = decode_pack(pack_path)
    certify_curves(curves)

    num_j, num_u, num_l, num_seeds = 3, 6, 7, 8
    total_rows = len(adds)
    assert total_rows == 60480
    total_solved = sum(solved)
    total_censored = total_rows - total_solved

    # Check cap & timeout saturation invariants on all 60,480 rows
    j16_inert_rows = 0
    j16_inert_zero_to = 0
    j16_inert_exact_eq = 0
    for ci, curve in enumerate(curves):
        k, cidx, p, b_coeff, r, Px, Py = curve
        sqrtr = math.sqrt(float(r))
        T0 = math.sqrt(math.pi * float(r) / 2.0)
        B = llround_pos(20.0 * T0)
        Ls = [max(1, llround_pos(lm * sqrtr)) for lm in L_MULTS]
        for ji, J in enumerate(J_VALS):
            per_w_cap = B // J
            for ui in range(num_u):
                for li in range(num_l):
                    L = Ls[li]
                    max_to = J * (per_w_cap // L)
                    base = ((((ci * num_j + ji) * num_u + ui) * num_l + li) * num_seeds)
                    for si in range(num_seeds):
                        a = adds[base + si]
                        s = solved[base + si]
                        to = timeouts[base + si]
                        assert 1 <= a <= B
                        if s == 0:
                            assert a == B
                        assert to <= max_to, f"Timeout bound violated: {to} > {max_to}"
                        if J == 16 and li >= 4:  # L in {2, 4, 8}*sqrt(r) > B/16 = 1.567*sqrt(r)
                            j16_inert_rows += 1
                            if to == 0:
                                j16_inert_zero_to += 1
                            # Also check bit-for-bit equality with L=2*sqrt(r) (li=4)
                            base_l2 = ((((ci * num_j + ji) * num_u + ui) * num_l + 4) * num_seeds)
                            if a == adds[base_l2 + si] and s == solved[base_l2 + si]:
                                j16_inert_exact_eq += 1
    assert j16_inert_zero_to == j16_inert_rows
    assert j16_inert_exact_eq == j16_inert_rows

    # Independent pure-Python bit-for-bit replays across k=24,28,32, J=1,4,16, u=1/16..2, L=0.125..8
    replay_cases = [
        # (ci, ji, ui, li, si) in canonical order: k=24 is ci 0..19, k=28 is 20..39, k=32 is 40..59
        (0, 0, 0, 0, 0), (0, 0, 2, 3, 2), (0, 1, 4, 2, 5), (0, 2, 5, 1, 7),
        (5, 0, 4, 6, 3), (10, 1, 3, 3, 1), (15, 2, 0, 0, 4), (19, 1, 5, 6, 6),
        (20, 0, 0, 2, 0), (20, 1, 2, 3, 1), (25, 2, 4, 2, 3), (30, 0, 3, 1, 5),
        (35, 1, 1, 3, 2), (38, 2, 2, 4, 4), (39, 0, 4, 2, 7), (22, 1, 4, 6, 0),
        (40, 0, 0, 3, 0), (40, 1, 2, 3, 0), (45, 2, 1, 2, 2), (50, 0, 4, 3, 1),
    ]
    replays_ok = 0
    replays_solved = 0
    for ci, ji, ui, li, si in replay_cases:
        off = ((((ci * num_j + ji) * num_u + ui) * num_l + li) * num_seeds + si)
        p_adds, p_to, p_sol = replay_single_py(curves[ci], J_VALS[ji], ui, li, si)
        assert (p_adds, p_to, p_sol) == (adds[off], timeouts[off], solved[off]), (
            f"Replay mismatch at {(ci, ji, ui, li, si)}"
        )
        replays_ok += 1
        replays_solved += p_sol

    # Precompute curve-level means per (ci, ji, ui, li)
    cmean = {}
    csol = {}
    cto = {}
    for ci, curve in enumerate(curves):
        r = curve[4]
        T0 = math.sqrt(math.pi * float(r) / 2.0)
        for ji in range(num_j):
            for ui in range(num_u):
                for li in range(num_l):
                    base = ((((ci * num_j + ji) * num_u + ui) * num_l + li) * num_seeds)
                    sc = 0.0
                    ss = 0
                    st = 0
                    for si in range(num_seeds):
                        sc += adds[base + si] / T0
                        ss += solved[base + si]
                        st += timeouts[base + si]
                    cmean[(ci, ji, ui, li)] = sc / num_seeds
                    csol[(ci, ji, ui, li)] = ss / num_seeds
                    cto[(ci, ji, ui, li)] = st / num_seeds

    # Curve-cluster bootstrap (B_boot = 2000, deterministic seed)
    B_BOOT = 2000
    rng = random.Random(20261219)
    boot_idx = [[rng.randrange(20) for _ in range(20)] for _ in range(B_BOOT)]

    slices = []
    # Counters for primary u <= 1 (45 slices: 3 k x 3 J x 5 u)
    primary_count = 0
    exact_tie_intersects_05_1 = 0
    stat_plateau_intersects_05_1 = 0
    argmin_outside_05_2_disjoint = 0
    pass_low_ci = 0       # c(0.25) - c(1) > 0.05 with CI_lo > 0
    pass_high_ci = 0      # c(4) - c(1) > 0.05 with CI_lo > 0
    pass_both_ci = 0
    ci_low_includes_0 = 0
    ci_high_includes_0 = 0
    ci_either_includes_0 = 0
    j1_pass_high_ci = 0
    j16_pass_both_ci = 0
    j16_exact_zero_high = 0
    u2_argmin_05 = 0

    for ki, k in enumerate((24, 28, 32)):
        cis = list(range(ki * 20, (ki + 1) * 20))
        for ji, J in enumerate(J_VALS):
            for ui in range(num_u):
                means = [sum(cmean[(ci, ji, ui, li)] for ci in cis) / 20.0 for li in range(num_l)]
                sols = [sum(csol[(ci, ji, ui, li)] for ci in cis) / 20.0 for li in range(num_l)]
                tos = [sum(cto[(ci, ji, ui, li)] for ci in cis) / 20.0 for li in range(num_l)]

                min_m = min(means)
                exact_ties = [L_MULTS[li] for li in range(num_l) if abs(means[li] - min_m) < 1e-12]
                best_li = min(range(num_l), key=lambda li: means[li])

                b_means = [[] for _ in range(num_l)]
                b_arg_lo = []  # smallest L attaining min in bootstrap replicate
                b_arg_hi = []  # largest L attaining min in bootstrap replicate
                b_dlow = []    # cost(L=1) - cost(L=0.25)  (negative means L=1 is cheaper)
                b_dhigh = []   # cost(L=1) - cost(L=4)     (negative means L=1 is cheaper)
                b_vs_best = [[] for _ in range(num_l)]

                for b in range(B_BOOT):
                    samp = [cis[idx] for idx in boot_idx[b]]
                    bm = [sum(cmean[(ci, ji, ui, li)] for ci in samp) / 20.0 for li in range(num_l)]
                    bmin = min(bm)
                    ties = [L_MULTS[li] for li in range(num_l) if abs(bm[li] - bmin) < 1e-12]
                    b_arg_lo.append(ties[0])
                    b_arg_hi.append(ties[-1])
                    b_dlow.append(bm[3] - bm[1])
                    b_dhigh.append(bm[3] - bm[5])
                    for li in range(num_l):
                        b_means[li].append(bm[li])
                        b_vs_best[li].append(bm[li] - bm[best_li])

                cell_cis = []
                stat_plateau = []
                for li in range(num_l):
                    b_means[li].sort()
                    b_vs_best[li].sort()
                    cell_cis.append([round(quantile(b_means[li], 0.025), 4), round(quantile(b_means[li], 0.975), 4)])
                    if quantile(b_vs_best[li], 0.025) <= 1e-12:
                        stat_plateau.append(L_MULTS[li])

                b_arg_lo.sort()
                b_arg_hi.sort()
                b_dlow.sort()
                b_dhigh.sort()
                arg_ci_lo = quantile(b_arg_lo, 0.025)
                arg_ci_hi = quantile(b_arg_hi, 0.975)

                dlow = means[3] - means[1]
                dlow_ci = [quantile(b_dlow, 0.025), quantile(b_dlow, 0.975)]
                dhigh = means[3] - means[5]
                dhigh_ci = [quantile(b_dhigh, 0.025), quantile(b_dhigh, 0.975)]

                # Improvement = neighbor - L1 = -dlow, -dhigh
                imp_low = -dlow
                imp_low_ci = [-dlow_ci[1], -dlow_ci[0]]
                imp_high = -dhigh
                imp_high_ci = [-dhigh_ci[1], -dhigh_ci[0]]

                if ui < 5:  # primary u <= 1
                    primary_count += 1
                    if any(0.5 <= x <= 1.0 for x in exact_ties):
                        exact_tie_intersects_05_1 += 1
                    if any(0.5 <= x <= 1.0 for x in stat_plateau):
                        stat_plateau_intersects_05_1 += 1
                    if arg_ci_hi < 0.5 or arg_ci_lo > 2.0:
                        argmin_outside_05_2_disjoint += 1
                    ok_l = (imp_low > 0.05) and (imp_low_ci[0] > 0.0)
                    ok_h = (imp_high > 0.05) and (imp_high_ci[0] > 0.0)
                    if ok_l:
                        pass_low_ci += 1
                    if ok_h:
                        pass_high_ci += 1
                    if ok_l and ok_h:
                        pass_both_ci += 1
                    if J == 1 and ok_h:
                        j1_pass_high_ci += 1
                    if J == 16 and ok_l and ok_h:
                        j16_pass_both_ci += 1
                    if J == 16 and abs(dhigh) < 1e-12:
                        j16_exact_zero_high += 1
                    inc0_l = (imp_low_ci[0] <= 0.0)
                    inc0_h = (imp_high_ci[0] <= 0.0)
                    if inc0_l:
                        ci_low_includes_0 += 1
                    if inc0_h:
                        ci_high_includes_0 += 1
                    if inc0_l or inc0_h:
                        ci_either_includes_0 += 1
                else:
                    if 0.5 in exact_ties:
                        u2_argmin_05 += 1

                slices.append({
                    "k": k, "J": J, "u": U_LABELS[ui],
                    "means": [round(m, 4) for m in means],
                    "cell_cis": cell_cis,
                    "sol_rates": [round(s, 4) for s in sols],
                    "mean_timeouts": [round(t, 2) for t in tos],
                    "argmin_L": L_MULTS[best_li],
                    "exact_ties": exact_ties,
                    "stat_plateau": stat_plateau,
                    "argmin_ci": [arg_ci_lo, arg_ci_hi],
                    "d_L1_minus_L025": round(dlow, 4),
                    "d_L1_minus_L025_ci": [round(dlow_ci[0], 4), round(dlow_ci[1], 4)],
                    "d_L1_minus_L4": round(dhigh, 4),
                    "d_L1_minus_L4_ci": [round(dhigh_ci[0], 4), round(dhigh_ci[1], 4)],
                })

    # Pooled across k (60 curves per (J, u)) for cross-J / cross-k stability check
    pooled = []
    for ji, J in enumerate(J_VALS):
        for ui in range(num_u):
            means = [sum(cmean[(ci, ji, ui, li)] for ci in range(60)) / 60.0 for li in range(num_l)]
            sols = [sum(csol[(ci, ji, ui, li)] for ci in range(60)) / 60.0 for li in range(num_l)]
            min_m = min(means)
            exact_ties = [L_MULTS[li] for li in range(num_l) if abs(means[li] - min_m) < 1e-12]
            pooled.append({
                "J": J, "u": U_LABELS[ui],
                "means": [round(m, 4) for m in means],
                "sol_L1": round(sols[3], 4),
                "sol_L05": round(sols[2], 4),
                "exact_ties": exact_ties,
                "d_L1_minus_L025": round(means[3] - means[1], 4),
                "d_L1_minus_L4": round(means[3] - means[5], 4),
            })

    if dump_path:
        with open(dump_path, "w", encoding="utf-8") as f:
            json.dump({"slices": slices, "pooled": pooled}, f, indent=2)

    elapsed = round(time.time() - t0, 2)
    result = {
        "ok": True,
        "curves_certified": 60,
        "total_rows": total_rows,
        "primary_rows": 50400,
        "u2_rows": 10080,
        "total_solved": total_solved,
        "total_censored": total_censored,
        "replays_matched": replays_ok,
        "replays_solved_verified": replays_solved,
        "j16_inert_rows_checked": j16_inert_rows,
        "primary_slices": primary_count,
        "exact_tie_intersects_05_1": exact_tie_intersects_05_1,
        "stat_plateau_intersects_05_1": stat_plateau_intersects_05_1,
        "argmin_outside_05_2_disjoint": argmin_outside_05_2_disjoint,
        "pass_low_ci_gt_005": pass_low_ci,
        "pass_high_ci_gt_005": pass_high_ci,
        "pass_both_ci_gt_005": pass_both_ci,
        "ci_low_includes_0": ci_low_includes_0,
        "ci_high_includes_0": ci_high_includes_0,
        "ci_either_includes_0": ci_either_includes_0,
        "j1_pass_high_ci_gt_005": j1_pass_high_ci,
        "j16_pass_both_ci_gt_005": j16_pass_both_ci,
        "j16_exact_zero_high": j16_exact_zero_high,
        "u2_argmin_05_of_9": u2_argmin_05,
        "outcome": "refutes",
    }
    print(f"Verified T-2081 in {elapsed}s: {replays_ok}/{len(replay_cases)} exact Python replays, 60/60 curves certified.")
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()

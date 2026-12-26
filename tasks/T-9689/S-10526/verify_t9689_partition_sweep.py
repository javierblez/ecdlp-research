#!/usr/bin/env python3
r"""
T-9689 (D-01, experiment): Finer partition-size sweep around s = 128 to pin down
saturation of mean c for canonical-negation Teske collision walks.

Tests all 7 requested partition sizes s in {80, 96, 112, 140, 160, 192, 224}
plus the anchor s = 128 at N = 200 paired instances/curve (6,400 blind solves)
on the exact 4 prime-order curves from precursor T-9623 (S-10497).

Uses exact Montgomery batch inversion across active walks for fast pure-stdlib
execution (~10-15 s), strictly unreduced scalar multiplication (no k %= r), and
deterministic seeding (SEED = 9689).
"""

import json
import math
import random
import statistics
import sys
import time

SEED = 9689
N_PER_CURVE = 200
S_REQUESTED = (80, 96, 112, 140, 160, 192, 224)
S_ALL = (80, 96, 112, 128, 140, 160, 192, 224)
MAX_S = max(S_ALL)

# Exact 4 prime-order curves from precursor T-9623 (S-10497): (p, a, b, (Px, Py), r)
CURVES = [
    (1016731, 508573, 828459, (0, 826900), 1017553),
    (413629, 62238, 45937, (0, 35174), 413597),
    (1023173, 787970, 908433, (2, 208072), 1022017),
    (684109, 558908, 508264, (1, 494982), 683461),
]


# ---------------------------------------------------------------------------
# Elliptic curve primitives & runtime certification
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def ec_on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_neg(P, p: int):
    return None if P is None else (P[0], (-P[1]) % p)


def ec_add(P, Q, a: int, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = ((3 * x1 * x1 + a) % p) * pow((2 * y1) % p, -1, p) % p
    else:
        m = ((y2 - y1) % p) * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, a: int, p: int):
    """Strictly unreduced double-and-add scalar multiplication (NO k %= r)."""
    if k < 0:
        raise ValueError("k must be non-negative")
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        k >>= 1
    return R


def batch_inv(vals, p: int):
    """Montgomery's trick: invert len(vals) nonzero residues mod p with 1 pow()."""
    n = len(vals)
    if n == 0:
        return []
    prods = [0] * n
    acc = 1
    for i in range(n):
        acc = (acc * vals[i]) % p
        prods[i] = acc
    inv_acc = pow(acc, -1, p)
    res = [0] * n
    for i in range(n - 1, 0, -1):
        res[i] = (inv_acc * prods[i - 1]) % p
        inv_acc = (inv_acc * vals[i]) % p
    res[0] = inv_acc
    return res


def certify_curve(p: int, a: int, b: int, P, r: int) -> bool:
    """Certify prime p, prime r, nonsingular E, P on E, unreduced [r]P=O, Hasse uniqueness."""
    if not (is_prime(p) and is_prime(r)):
        return False
    disc = (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p
    if disc == 0:
        return False
    if P is None or not ec_on_curve(P, a, b, p):
        return False
    if ec_mul(r, P, a, p) is not None:
        return False
    if ec_mul(r - 1, P, a, p) != ec_neg(P, p):
        return False
    # Hasse bound |p + 1 - r| <= 2*sqrt(p) and 2*r > p + 1 + 2*sqrt(p) => #E(F_p) = r uniquely
    diff = abs(p + 1 - r)
    if diff * diff > 4 * p:
        return False
    if 2 * r <= p + 1 + math.isqrt(4 * p):
        return False
    return True


def precompute_offsets_batched(P, Qs, a: int, p: int, r: int, max_s: int):
    """
    Precompute M[ti][j] = [j+1]P + [2^j]Q_ti for all N targets ti and j in 0..max_s-1,
    matching precursor S-10497's offset definition, using Montgomery batch inversion.
    """
    n = len(Qs)
    ra = [(j + 1) % r for j in range(max_s)]
    rb = [pow(2, j, r) for j in range(max_s)]

    # Curve-constant P_mults[j] = [j+1]P
    P_mults = [None] * max_s
    curP = P
    for j in range(max_s):
        P_mults[j] = curP
        curP = ec_add(curP, P, a, p)

    # Batched doubling of Q_cur[ti] = [2^j]Q_ti and batched addition P_mults[j] + Q_cur[ti]
    M_all = [[None] * max_s for _ in range(n)]
    Q_cur = list(Qs)
    for j in range(max_s):
        Pj = P_mults[j]
        px, py = Pj
        # Batch add Pj + Q_cur[ti]
        add_idx = []
        add_den = []
        add_num = []
        for ti in range(n):
            Q = Q_cur[ti]
            if Q is None:
                M_all[ti][j] = Pj
            elif Q[0] == px:
                M_all[ti][j] = ec_add(Pj, Q, a, p)
            else:
                add_idx.append(ti)
                add_den.append((Q[0] - px) % p)
                add_num.append((Q[1] - py) % p)
        if add_idx:
            invs = batch_inv(add_den, p)
            for ti, num, iv in zip(add_idx, add_num, invs):
                qx = Q_cur[ti][0]
                m = (num * iv) % p
                x3 = (m * m - px - qx) % p
                y3 = (m * (px - x3) - py) % p
                M_all[ti][j] = (x3, y3)

        if j + 1 < max_s:
            # Batch double Q_cur[ti]
            dbl_idx = []
            dbl_den = []
            for ti in range(n):
                Q = Q_cur[ti]
                if Q is None or Q[1] == 0:
                    Q_cur[ti] = None
                else:
                    dbl_idx.append(ti)
                    dbl_den.append((2 * Q[1]) % p)
            if dbl_idx:
                invs = batch_inv(dbl_den, p)
                for ti, iv in zip(dbl_idx, invs):
                    qx, qy = Q_cur[ti]
                    m = ((3 * qx * qx + a) % p) * iv % p
                    x3 = (m * m - 2 * qx) % p
                    y3 = (m * (qx - x3) - qy) % p
                    Q_cur[ti] = (x3, y3)

    return ra, rb, M_all


def run_batched_walks(p: int, a: int, r: int, ra, rb, M_all, s: int, cap: int):
    """
    Execute N blind canonical-negation Teske x-mod-s walks in lockstep using
    Montgomery batch inversion (mathematically identical to running each walk
    independently, with 1 mod-inv per batch step).

    Walk specification:
      - Start at R = O, aa = 0, bb = 0, visited = {}
      - Step: region = (R[0] % s) if R is not None else 0
              R <- R + M[region], aa <- (aa + ra[region]) % r, bb <- (bb + rb[region]) % r
              Canonicalize in-place: if R is not None and 2*R[1] > p:
                  R <- (R[0], p - R[1]), aa <- (-aa) % r, bb <- (-bb) % r
      - Collision check on canonical R in visited:
          Since R == [aa]P + [bb]Q and R0 == [a0]P + [b0]Q with R == R0 in E(F_p),
          db = (bb - b0) % r != 0 immediately recovers k = (a0 - aa) * db^{-1} mod r.
          If db == 0 (fruitless cycle/repeat), execute deterministic double-on-cycle
          escape (R <- 2R, aa <- 2aa, bb <- 2bb, canonicalize in-place, retain visited)
          and count the escape in both escapes and total_steps.
    Returns lists: (ks_rec, steps_total, steps_no_esc, escapes_list).
    """
    n = len(M_all)
    half_p = p >> 1

    R_arr = [None] * n
    aa_arr = [0] * n
    bb_arr = [0] * n
    vis_arr = [{} for _ in range(n)]
    steps_arr = [0] * n
    esc_arr = [0] * n
    ks_rec = [None] * n

    active = list(range(n))

    while active:
        # Phase 1: determine addend M[ti][region] and batch-invert denominators
        ops_idx = []
        ops_mode = []  # 0 = distinct add, 1 = double
        ops_den = []
        ops_num = []
        ops_M = []
        direct_done = []

        for ti in active:
            R = R_arr[ti]
            region = 0 if R is None else (R[0] % s)
            M = M_all[ti][region]
            aa_arr[ti] = (aa_arr[ti] + ra[region]) % r
            bb_arr[ti] = (bb_arr[ti] + rb[region]) % r
            steps_arr[ti] += 1

            if R is None:
                R_arr[ti] = M
                direct_done.append(ti)
            elif M is None:
                direct_done.append(ti)
            else:
                x1, y1 = R
                x2, y2 = M
                if x1 == x2:
                    if (y1 + y2) % p == 0:
                        R_arr[ti] = None
                        direct_done.append(ti)
                    else:
                        ops_idx.append(ti)
                        ops_mode.append(1)
                        ops_den.append((2 * y1) % p)
                        ops_num.append((3 * x1 * x1 + a) % p)
                        ops_M.append(M)
                else:
                    ops_idx.append(ti)
                    ops_mode.append(0)
                    ops_den.append((x2 - x1) % p)
                    ops_num.append((y2 - y1) % p)
                    ops_M.append(M)

        if ops_idx:
            invs = batch_inv(ops_den, p)
            for ti, mode, num, iv, M in zip(ops_idx, ops_mode, ops_num, invs, ops_M):
                x1, y1 = R_arr[ti]
                x2 = x1 if mode == 1 else M[0]
                lam = (num * iv) % p
                x3 = (lam * lam - x1 - x2) % p
                y3 = (lam * (x1 - x3) - y1) % p
                R_arr[ti] = (x3, y3)

        # Phase 2: canonicalize in-place & check collisions; collect cycle-escape doublings
        esc_idx = []
        esc_den = []
        esc_num = []
        next_active = []

        for ti in active:
            R = R_arr[ti]
            if R is not None and R[1] > half_p:
                R = (R[0], p - R[1])
                R_arr[ti] = R
                aa_arr[ti] = (-aa_arr[ti]) % r
                bb_arr[ti] = (-bb_arr[ti]) % r

            vis = vis_arr[ti]
            prev = vis.get(R)
            if prev is not None:
                a0, b0 = prev
                aa = aa_arr[ti]
                bb = bb_arr[ti]
                db = (bb - b0) % r
                if db != 0:
                    ks_rec[ti] = ((a0 - aa) * pow(db, -1, r)) % r
                    continue  # solved!
                # Fruitless collision/cycle -> deterministic double-on-cycle escape (table retained)
                esc_arr[ti] += 1
                steps_arr[ti] += 1
                aa_arr[ti] = (2 * aa) % r
                bb_arr[ti] = (2 * bb) % r
                if R is not None and R[1] != 0:
                    esc_idx.append(ti)
                    esc_den.append((2 * R[1]) % p)
                    esc_num.append((3 * R[0] * R[0] + a) % p)
                else:
                    R_arr[ti] = None
                if steps_arr[ti] < cap:
                    next_active.append(ti)
            else:
                vis[R] = (aa_arr[ti], bb_arr[ti])
                if steps_arr[ti] < cap:
                    next_active.append(ti)

        # Phase 3: apply batched escape doublings & canonicalize in-place
        if esc_idx:
            invs = batch_inv(esc_den, p)
            for ti, num, iv in zip(esc_idx, esc_num, invs):
                x1, y1 = R_arr[ti]
                lam = (num * iv) % p
                x3 = (lam * lam - 2 * x1) % p
                y3 = (lam * (x1 - x3) - y1) % p
                if y3 > half_p:
                    y3 = p - y3
                    aa_arr[ti] = (-aa_arr[ti]) % r
                    bb_arr[ti] = (-bb_arr[ti]) % r
                R_arr[ti] = (x3, y3)

        active = next_active

    steps_no_esc = [st - es for st, es in zip(steps_arr, esc_arr)]
    return ks_rec, steps_arr, steps_no_esc, esc_arr


# ---------------------------------------------------------------------------
# Statistics helpers (pure stdlib)
# ---------------------------------------------------------------------------

def mean_sd_ci95(vals):
    n = len(vals)
    m = sum(vals) / n
    sd = statistics.stdev(vals)
    sem = sd / math.sqrt(n)
    ci = 1.959963984540054 * sem
    return m, sd, sem, ci


def norm_sf_two_sided(z: float) -> float:
    return math.erfc(abs(z) / math.sqrt(2.0))


def paired_delta_stats(vals_a, vals_b):
    """Paired stats for (vals_b - vals_a)."""
    diffs = [b - a for a, b in zip(vals_a, vals_b)]
    m, sd, sem, ci = mean_sd_ci95(diffs)
    z = m / sem if sem > 0 else 0.0
    p_val = norm_sf_two_sided(z)
    return {
        "delta": m,
        "sem": sem,
        "ci95_lo": m - ci,
        "ci95_hi": m + ci,
        "z": z,
        "p": p_val,
        "sig_05": (p_val < 0.05),
    }


def chi2_sf_approx(x: float, df: int) -> float:
    """Wilson-Hilferty approximation for chi^2 survival function (accurate for df >= 5)."""
    if x <= 0.0:
        return 1.0
    k = float(df)
    z = ((x / k) ** (1.0 / 3.0) - (1.0 - 2.0 / (9.0 * k))) / math.sqrt(2.0 / (9.0 * k))
    return 0.5 * math.erfc(z / math.sqrt(2.0))


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)

    violations = 0
    total_runs = 0
    total_solved = 0
    failures = 0

    pooled_c = {s: [] for s in S_ALL}
    pooled_c_no_esc = {s: [] for s in S_ALL}
    pooled_esc = {s: [] for s in S_ALL}
    pooled_steps = {s: [] for s in S_ALL}
    per_curve_c = {s: [] for s in S_ALL}

    print(f"T-9689: Finer partition-size sweep s in {list(S_ALL)} at N={N_PER_CURVE}/curve (SEED={SEED})")
    print("-" * 108)

    for ci, (p, a, b, P, r) in enumerate(CURVES, 1):
        if not certify_curve(p, a, b, P, r):
            violations += 1
            raise RuntimeError(f"Curve {ci} certification failed")

        norm = math.sqrt(math.pi * r / 4.0)
        cap = int(40.0 * math.sqrt(r)) + 1000

        # N=200 paired random target scalars shared across all s
        ks_true = [rng.randrange(1, r) for _ in range(N_PER_CURVE)]
        Qs = [ec_mul(k, P, a, p) for k in ks_true]
        ra, rb, M_all = precompute_offsets_batched(P, Qs, a, p, r, MAX_S)

        curve_line = [f"C{ci}(r={r}):"]
        for s in S_ALL:
            ks_rec, st_tot, st_no, esc = run_batched_walks(p, a, r, ra, rb, M_all, s, cap)
            c_vals = []
            for ti in range(N_PER_CURVE):
                total_runs += 1
                kr = ks_rec[ti]
                if kr is None:
                    failures += 1
                    violations += 1
                    continue
                if kr != ks_true[ti] or ec_mul(kr, P, a, p) != Qs[ti]:
                    violations += 1
                else:
                    total_solved += 1
                c_val = st_tot[ti] / norm
                c_vals.append(c_val)
                pooled_c[s].append(c_val)
                pooled_c_no_esc[s].append(st_no[ti] / norm)
                pooled_esc[s].append(esc[ti])
                pooled_steps[s].append(st_tot[ti])
            per_curve_c[s].append(sum(c_vals) / len(c_vals))
            curve_line.append(f"s{s}={per_curve_c[s][-1]:.3f}")
        print("  " + " ".join(curve_line))

    print("-" * 108)
    print("Pooled results (N = 800 paired instances per s):")
    s_stats = {}
    for s in S_ALL:
        m, sd, sem, ci = mean_sd_ci95(pooled_c[s])
        m_no, _, _, _ = mean_sd_ci95(pooled_c_no_esc[s])
        m_esc = sum(pooled_esc[s]) / len(pooled_esc[s])
        esc_rate = sum(pooled_esc[s]) / sum(pooled_steps[s])
        theory_esc_rate = 1.0 / (2.0 * s)
        s_stats[s] = {
            "mean_c": m,
            "sd_c": sd,
            "sem_c": sem,
            "ci95_half": ci,
            "ci95_lo": m - ci,
            "ci95_hi": m + ci,
            "mean_c_no_esc": m_no,
            "mean_escapes": m_esc,
            "esc_rate_per_step": esc_rate,
            "theory_esc_rate": theory_esc_rate,
        }
        tag = " (anchor)" if s == 128 else ""
        print(
            f"  s={s:3d}{tag:9s} | mean_c={m:.4f} +- {ci:.4f} [{m-ci:.4f}, {m+ci:.4f}] | "
            f"c_no_esc={m_no:.4f} | mean_esc={m_esc:5.2f} | esc/step={esc_rate:.5f} (1/2s={theory_esc_rate:.5f})"
        )

    # Identify s_min over requested 7 values AND over all 8 values
    s_min_requested = min(S_REQUESTED, key=lambda s: s_stats[s]["mean_c"])
    s_min_all = min(S_ALL, key=lambda s: s_stats[s]["mean_c"])

    # Adjacent-s paired deltas across S_ALL and across S_REQUESTED (including 112->140)
    print("-" * 108)
    print("Paired adjacent-s deltas (c(s2) - c(s1), N=800 paired):")
    adj_pairs_all = list(zip(S_ALL[:-1], S_ALL[1:]))
    adj_pairs_req = list(zip(S_REQUESTED[:-1], S_REQUESTED[1:]))
    extra_pairs = [(112, 140), (80, 128), (128, 224), (80, 224)]
    all_pairs = []
    seen_p = set()
    for pr in adj_pairs_all + extra_pairs:
        if pr not in seen_p:
            seen_p.add(pr)
            all_pairs.append(pr)

    delta_map = {}
    sig_adj_all_cnt = 0
    sig_adj_req_cnt = 0
    for s1, s2 in all_pairs:
        st = paired_delta_stats(pooled_c[s1], pooled_c[s2])
        delta_map[(s1, s2)] = st
        if (s1, s2) in adj_pairs_all and st["sig_05"]:
            sig_adj_all_cnt += 1
        if (s1, s2) in adj_pairs_req and st["sig_05"]:
            sig_adj_req_cnt += 1
        print(
            f"  {s1:3d} -> {s2:3d}: delta={st['delta']:+.4f} (SE={st['sem']:.4f}) "
            f"CI95=[{st['ci95_lo']:+.4f}, {st['ci95_hi']:+.4f}] z={st['z']:+.3f} p={st['p']:.4f} "
            f"sig={st['sig_05']}"
        )

    # Omnibus flatness / Cochran-Q test across the 7 requested s values (df = 6) and all 8 (df = 7)
    def cochran_flatness(s_list):
        ws = [1.0 / (s_stats[s]["sem_c"] ** 2) for s in s_list]
        wbar = sum(w * s_stats[s]["mean_c"] for w, s in zip(ws, s_list)) / sum(ws)
        Q = sum(w * ((s_stats[s]["mean_c"] - wbar) ** 2) for w, s in zip(ws, s_list))
        df = len(s_list) - 1
        return Q, df, chi2_sf_approx(Q, df)

    Q_req, df_req, p_req = cochran_flatness(S_REQUESTED)
    Q_all, df_all, p_all = cochran_flatness(S_ALL)

    # Check if s_min is significantly better than s=128 or s=80 or s=224
    d_min_vs_128 = paired_delta_stats(pooled_c[128], pooled_c[s_min_requested])

    # Monotonicity of escape rate across S_ALL
    esc_rates = [s_stats[s]["esc_rate_per_step"] for s in S_ALL]
    esc_rate_strictly_decreasing = all(esc_rates[i] > esc_rates[i + 1] for i in range(len(esc_rates) - 1))

    elapsed = time.perf_counter() - t0
    print("-" * 108)
    print(
        f"Summary: total_solved={total_solved}/{total_runs}, failures={failures}, violations={violations} | "
        f"s_min(req7)={s_min_requested} (c={s_stats[s_min_requested]['mean_c']:.4f}), "
        f"s_min(all8)={s_min_all} (c={s_stats[s_min_all]['mean_c']:.4f}), "
        f"s=128 c={s_stats[128]['mean_c']:.4f}"
    )
    print(
        f"Omnibus flatness: Q(req7,df={df_req})={Q_req:.3f} (p={p_req:.4f}), "
        f"Q(all8,df={df_all})={Q_all:.3f} (p={p_all:.4f}) | "
        f"sig_adj(all8)={sig_adj_all_cnt}/7, sig_adj(req7)={sig_adj_req_cnt}/6 | "
        f"esc_rate_monotone_dec={esc_rate_strictly_decreasing}"
    )
    print(f"[timing] elapsed_s={elapsed:.3f}", file=sys.stderr)

    result = {
        "ok": (violations == 0 and total_solved == total_runs and failures == 0),
        "seed": SEED,
        "curves_tested": len(CURVES),
        "n_per_curve": N_PER_CURVE,
        "pooled_n_per_s": len(CURVES) * N_PER_CURVE,
        "total_runs": total_runs,
        "total_solved": total_solved,
        "failures": failures,
        "violations": violations,
        "s_min_requested7": s_min_requested,
        "s_min_all8": s_min_all,
        "min_mean_c_requested7": round(s_stats[s_min_requested]["mean_c"], 6),
        "min_mean_c_all8": round(s_stats[s_min_all]["mean_c"], 6),
        "sig_adj_deltas_all8_count": sig_adj_all_cnt,
        "sig_adj_deltas_req7_count": sig_adj_req_cnt,
        "omnibus_Q_req7_df6": round(Q_req, 4),
        "omnibus_p_req7": round(p_req, 4),
        "omnibus_Q_all8_df7": round(Q_all, 4),
        "omnibus_p_all8": round(p_all, 4),
        "esc_rate_strictly_decreasing": esc_rate_strictly_decreasing,
        "delta_80_to_128": round(delta_map[(80, 128)]["delta"], 6),
        "delta_80_to_128_p": round(delta_map[(80, 128)]["p"], 4),
        "delta_128_to_224": round(delta_map[(128, 224)]["delta"], 6),
        "delta_128_to_224_p": round(delta_map[(128, 224)]["p"], 4),
        "delta_80_to_224": round(delta_map[(80, 224)]["delta"], 6),
        "delta_80_to_224_p": round(delta_map[(80, 224)]["p"], 4),
        "delta_smin_vs_128": round(d_min_vs_128["delta"], 6),
        "delta_smin_vs_128_p": round(d_min_vs_128["p"], 4),
    }
    for s in S_ALL:
        result[f"s{s}_mean_c"] = round(s_stats[s]["mean_c"], 6)
        result[f"s{s}_ci95_half"] = round(s_stats[s]["ci95_half"], 6)
        result[f"s{s}_mean_esc"] = round(s_stats[s]["mean_escapes"], 4)
        result[f"s{s}_esc_rate"] = round(s_stats[s]["esc_rate_per_step"], 6)
    for s1, s2 in adj_pairs_all:
        st = delta_map[(s1, s2)]
        result[f"delta_{s1}_{s2}"] = round(st["delta"], 6)
        result[f"delta_{s1}_{s2}_p"] = round(st["p"], 4)
    result["delta_112_140"] = round(delta_map[(112, 140)]["delta"], 6)
    result["delta_112_140_p"] = round(delta_map[(112, 140)]["p"], 4)

    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()

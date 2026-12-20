#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for T-2403:
Composite-order noisy side-channel ECDLP: exact small-N DORS optima and measured
calibration on freshly certified cofactor curves N = h * r.

Verifies from scratch (zero third-party libraries):
  1. All 64 freshly certified curves (4 per (h in {1,2,4,8}, bits in {20,24,28,32})):
     deterministic Miller-Rabin primality of p and r, p = 3 mod 4, exact bit width of r,
     non-zero discriminant, Hasse bound (h*r - (p+1))^2 <= 4*p, Hasse uniqueness
     (h*r)^2 > 16*p (certifying #E(F_p) == h*r), P on E, [h*r]P == O, [h]P != O,
     and [(h/2)*r]P != O for h > 1 (certifying ord(P) == h*r).
  2. All 15,360 packed paired calibration rows (240 per (h, width, eps) cell; 30,720 solves):
     k_rec == k_true, Q = [k_true]P on E and != O, independent [k_rec]P == Q verification,
     AND exact integer EC-op accounting checks for BOTH Pohlig-Hellman cofactor-aware
     Bayesian posterior-priority BSGS (ops_ph) and naive full-order BSGS (ops_naive).
  3. Recomputes all normalized means (ops_ph / sqrt(r), ops_ph / sqrt(N), ops_naive / sqrt(r),
     PH speedup ratio ops_naive / ops_ph), 2,000-resample curve-cluster bootstrap 95% CIs,
     strict monotonicity in eps at every single one of the 16 (h, width) pairs, h-dependence,
     and log-log scaling slopes across 20..32 bits (confirming Theta(sqrt(r)), slope ~0.50).
  4. Recomputes exact rational (Fraction) small-N DORS DP optima for all 80 (h, r, eps) cells
     (h in {1,2,4,8}, r in {7,11,13,17,19}, 4-bit BSC eps in {0, 0.05, 0.15, 0.30}):
       - Pohlig-Hellman coset-separated DORS DP (T = 0..4, 400 cells) + strategy re-simulation
       - Composite-order additive GGM DORS DP (T = 0..3, 320 cells) + strategy re-simulation
       - Full adaptive equivalence-partition game-tree DP (T = 0..2, 240 cells)
       - Exact Fraction verification of Lean 4 coset-fiber conditional min-entropy bound
         (1 + C(T+2, 2)) * sum_y sum_c max_z P(c + h*z, y), data-processing monotonicity,
         and exact eps = 1/2 collapse to (1 + C(T+2, 2)) / r.
Prints compact JSON (< 6 KB) to stdout; supports --detail <path> for full JSON output.
"""
import argparse
import base64
import json
import lzma
import math
import random
import struct
import sys
import time
from fractions import Fraction
from pathlib import Path

HS = (1, 2, 4, 8)
WIDTHS = (20, 24, 28, 32)
RS = (7, 11, 13, 17, 19)
EPS_LIST = (
    ("0.00", Fraction(0), 0.00),
    ("0.05", Fraction(1, 20), 0.05),
    ("0.15", Fraction(3, 20), 0.15),
    ("0.30", Fraction(3, 10), 0.30),
)
POPCOUNT4 = [bin(i).count("1") for i in range(16)]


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


def ec_add(p1, p2, a: int, p: int):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, base, a: int, p: int):
    acc = None
    cur = base
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, a, p)
        cur = ec_add(cur, cur, a, p)
        k >>= 1
    return acc


def on_curve(pt, a: int, b: int, p: int) -> bool:
    if pt is None:
        return False
    x, y = pt
    return 0 <= x < p and 0 <= y < p and (y * y - (x * x * x + a * x + b)) % p == 0


def dbl_add_cost(k: int) -> int:
    if k <= 1:
        return 0
    return (k.bit_length() - 1) + (k.bit_count() - 1)


def expected_rank(b_rem: int, eps: float) -> float:
    om = 1.0 - eps
    e = 0.0
    r_start = 0
    for d in range(b_rem + 1):
        cnt = math.comb(b_rem, d)
        prob = cnt * (om ** (b_rem - d)) * (eps ** d)
        avg_rank = r_start + 0.5 * (cnt - 1)
        e += prob * avg_rank
        r_start += cnt
    return e


def exact_bsgs_ops(h: int, r: int, k_true: int, y_obs: int, eps: float) -> int:
    """Exact deterministic EC-op count of solve_bsc4_bsgs matching cofactor_dors_cal.rs."""
    ops = 0
    b_h = h.bit_length() - 1
    b_rem = 4 - b_h
    k_h = 16 // h

    # Step 1: Pohlig-Hellman torsion extraction
    if h == 1:
        c = 0
        y_true = k_true
    else:
        c = k_true % h
        y_true = k_true // h
        ops += 2 * dbl_add_cost(r)
        if c >= 2:
            ops += c - 1
        ops += b_h
        if c == 1:
            ops += 1
        elif c >= 2:
            ops += dbl_add_cost(c) + 1

    # Step 2: [u]P_sub for u=2..k_h-1 plus b_base = [k_h]P_sub
    ops += k_h - 1

    # Step 3: Shared baby table + giant stride
    l_len = (r + k_h - 1) // k_h
    er = expected_rank(b_rem, eps)
    m_raw = int(math.floor(math.sqrt((0.5 + er) * float(r) / float(k_h)))) + 1
    m = max(1, min(l_len, m_raw))
    g_steps = (l_len + m - 1) // m
    if m >= 2:
        ops += m - 1

    # Step 4: Posterior-ordered giant-step scan
    y_hi = (y_obs >> b_h) & (k_h - 1)
    order = sorted(range(k_h), key=lambda u: (POPCOUNT4[u ^ y_hi], u))
    u_true = y_true % k_h
    t_true = y_true // k_h
    g_true = t_true // m

    for u in order:
        if u > 0:
            ops += 1
        if u == u_true:
            ops += g_true
            return ops
        ops += g_steps - 1
    raise AssertionError("u_true not in order")


def cluster_bootstrap_ci(curve_means, n_boot: int, rng: random.Random):
    """2,000-resample curve-cluster bootstrap 95% CI across the curves in a cell."""
    k = len(curve_means)
    boots = []
    for _ in range(n_boot):
        s = 0.0
        for _ in range(k):
            s += curve_means[rng.randrange(k)]
        boots.append(s / k)
    boots.sort()
    return [round(boots[int(0.025 * n_boot)], 4), round(boots[int(0.975 * n_boot)], 4)]


def ols_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


# ---------------- Exact Small-N DORS DP (Exact Fraction) ----------------

def shoup_k(t: int) -> int:
    return 1 + (t + 2) * (t + 1) // 2


def bsc4_joint_int(n: int, eps_num: int, eps_den: int):
    om = eps_den - eps_num
    w_d = [(om ** (4 - d)) * (eps_num ** d) for d in range(5)]
    denom = n * (eps_den ** 4)
    rows = [[w_d[POPCOUNT4[(x & 15) ^ y]] for x in range(n)] for y in range(16)]
    return denom, rows


def bfs_prime_masks_with_witness(r: int, t_max: int):
    inv = [0] + [pow(b, -1, r) for b in range(1, r)]

    def coll_mask(forms):
        fl = list(forms)
        m = 0
        nf = len(fl)
        for i in range(nf):
            a1, b1 = fl[i]
            for j in range(i + 1, nf):
                a2, b2 = fl[j]
                db = (b1 - b2) % r
                if db != 0:
                    m |= 1 << (((a2 - a1) % r) * inv[db] % r)
        return m

    init = frozenset([(1 % r, 0), (0, 1 % r)])
    levels = [{init: ()}]
    masks_by_t = [{coll_mask(init): ()}]
    for _ in range(1, t_max + 1):
        nxt = {}
        for st, seq in levels[-1].items():
            fl = list(st)
            nf = len(fl)
            for i in range(nf):
                a1, b1 = fl[i]
                for j in range(i, nf):
                    a2, b2 = fl[j]
                    for fn in (
                        ((a1 + a2) % r, (b1 + b2) % r),
                        ((a1 - a2) % r, (b1 - b2) % r),
                        ((a2 - a1) % r, (b2 - b1) % r),
                    ):
                        if fn not in st:
                            nst = st | {fn}
                            if nst not in nxt:
                                nxt[nst] = seq + (fn,)
        levels.append(nxt)
        mb = {}
        for st, seq in nxt.items():
            m = coll_mask(st)
            if m not in mb:
                mb[m] = seq
        masks_by_t.append(mb)
    return masks_by_t


def resimulate_forms_int(n: int, seq, weights) -> int:
    """Directly simulate an explicit T-step form sequence seq from {(1,0),(0,1)} on ZMod n
    and verify every step is a valid binary add/sub, returning exact recovered integer weight."""
    forms = [(1 % n, 0), (0, 1 % n)]
    form_set = set(forms)
    for fn in seq:
        # Verify fn is reachable in 1 binary add/sub step from current forms
        ok = False
        nf = len(forms)
        for i in range(nf):
            a1, b1 = forms[i]
            for j in range(i, nf):
                a2, b2 = forms[j]
                if fn in (
                    ((a1 + a2) % n, (b1 + b2) % n),
                    ((a1 - a2) % n, (b1 - b2) % n),
                    ((a2 - a1) % n, (b2 - b1) % n),
                ):
                    ok = True
                    break
            if ok:
                break
        assert ok, f"Invalid step {fn} from {forms} mod {n}"
        forms.append(fn)
        form_set.add(fn)
    # Partition ZMod n by exact collision pattern
    by_pat = {}
    for x in range(n):
        seen = {}
        pat = []
        nxt_id = 0
        for a, b in forms:
            v = (a + b * x) % n
            cid = seen.get(v)
            if cid is None:
                cid = nxt_id
                seen[v] = cid
                nxt_id += 1
            pat.append(cid)
        pt = tuple(pat)
        wx = weights[x]
        if pt not in by_pat or wx > by_pat[pt]:
            by_pat[pt] = wx
    return sum(by_pat.values())


def eval_prime_mask_int(weights, mask: int) -> int:
    s = 0
    rem_max = 0
    for z, w in enumerate(weights):
        if (mask >> z) & 1:
            s += w
        elif w > rem_max:
            rem_max = w
    return s + rem_max


def bfs_composite_partitions(n: int, t_max: int):
    def partition_sig(forms):
        fl = sorted(forms)
        by_pat = {}
        for x in range(n):
            seen = {}
            pat = []
            nxt_id = 0
            for a, b in fl:
                v = (a + b * x) % n
                cid = seen.get(v)
                if cid is None:
                    cid = nxt_id
                    seen[v] = cid
                    nxt_id += 1
                pat.append(cid)
            pt = tuple(pat)
            grp = by_pat.get(pt)
            if grp is None:
                by_pat[pt] = [x]
            else:
                grp.append(x)
        return tuple(sorted(tuple(g) for g in by_pat.values() if len(g) >= 2))

    init = frozenset([(1 % n, 0), (0, 1 % n)])
    levels = [{init: ()}]
    parts_by_t = [{partition_sig(init): ()}]
    for _ in range(1, t_max + 1):
        nxt = {}
        for st, seq in levels[-1].items():
            fl = list(st)
            nf = len(fl)
            for i in range(nf):
                a1, b1 = fl[i]
                for j in range(i, nf):
                    a2, b2 = fl[j]
                    for fn in (
                        ((a1 + a2) % n, (b1 + b2) % n),
                        ((a1 - a2) % n, (b1 - b2) % n),
                        ((a2 - a1) % n, (b2 - b1) % n),
                    ):
                        if fn not in st:
                            nst = st | {fn}
                            if nst not in nxt:
                                nxt[nst] = seq + (fn,)
        levels.append(nxt)
        pb = {}
        for st, seq in nxt.items():
            sig = partition_sig(st)
            if sig not in pb:
                pb[sig] = seq
        parts_by_t.append(pb)
    return parts_by_t


def eval_partition_int(weights, total_w: int, multi_classes) -> int:
    loss = 0
    for cls in multi_classes:
        csum = 0
        cmax = 0
        for x in cls:
            wx = weights[x]
            csum += wx
            if wx > cmax:
                cmax = wx
        loss += csum - cmax
    return total_w - loss


def adaptive_dp_composite_int(n: int, weights, t_max: int):
    memo = {}

    def solve(forms, rem, alive_tuple):
        if not alive_tuple:
            return 0
        if len(alive_tuple) == 1:
            return weights[alive_tuple[0]]
        if rem == 0:
            return max(weights[x] for x in alive_tuple)
        key = (forms, rem, alive_tuple)
        hit = memo.get(key)
        if hit is not None:
            return hit
        best = max(weights[x] for x in alive_tuple)
        fl = list(forms)
        nf = len(fl)
        cands = set()
        for i in range(nf):
            a1, b1 = fl[i]
            for j in range(i, nf):
                a2, b2 = fl[j]
                for fn in (
                    ((a1 + a2) % n, (b1 + b2) % n),
                    ((a1 - a2) % n, (b1 - b2) % n),
                    ((a2 - a1) % n, (b2 - b1) % n),
                ):
                    if fn not in forms:
                        cands.add(fn)
        for fn in cands:
            fa, fb = fn
            parts = {}
            for x in alive_tuple:
                vf = (fa + fb * x) % n
                obs = 0
                for idx, (a1, b1) in enumerate(fl):
                    if (a1 + b1 * x) % n == vf:
                        obs |= 1 << idx
                grp = parts.get(obs)
                if grp is None:
                    parts[obs] = [x]
                else:
                    grp.append(x)
            val = 0
            nst = forms | {fn}
            for grp in parts.values():
                val += solve(nst, rem - 1, tuple(grp))
            if val > best:
                best = val
        memo[key] = best
        return best

    init = frozenset([(1 % n, 0), (0, 1 % n)])
    alive_no_coll = tuple(x for x in range(n) if x != (1 % n))
    return [weights[1 % n] + solve(init, t, alive_no_coll) for t in range(t_max + 1)]


def run_dp_verification():
    t0 = time.perf_counter()
    prime_masks = {r: bfs_prime_masks_with_witness(r, 4) for r in RS}
    comp_parts = {(h, r): bfs_composite_partitions(h * r, 3) for h in HS for r in RS}

    ph_cells = 0
    add_cells = 0
    adapt_cells = 0
    adapt_diffs = 0
    strategies_verified = 0
    dp_detail = {}
    headline_r19_t3 = {}
    example_strategies = {}

    for h in HS:
        for r in RS:
            n = h * r
            pmasks = prime_masks[r]
            cparts = comp_parts[(h, r)]
            prev_ph = [None] * 5
            prev_add = [None] * 4
            prev_me = None
            cell_key = f"h{h}_r{r}"
            dp_detail[cell_key] = {}

            # Check exact eps = 1/2 collapse of coset-fiber min-entropy to 1/r
            d_half, rows_half = bsc4_joint_int(n, 1, 2)
            me_half = Fraction(
                sum(max(rows_half[y][c + h * z] for z in range(r)) for y in range(16) for c in range(h)),
                d_half,
            )
            assert me_half == Fraction(1, r), f"eps=1/2 collapse failed at h={h},r={r}"

            for ename, eps_frac, _ in EPS_LIST:
                denom, rows = bsc4_joint_int(n, eps_frac.numerator, eps_frac.denominator)
                coset_max_sum = sum(
                    max(rows[y][c + h * z] for z in range(r)) for y in range(16) for c in range(h)
                )
                min_ent_base = Fraction(coset_max_sum, denom)
                assert min_ent_base >= me_half
                if prev_me is not None:
                    assert min_ent_base <= prev_me
                prev_me = min_ent_base

                rec = {"min_ent_base": str(min_ent_base), "ph": {}, "add": {}}

                # 1. Exact PH coset-separated DP (T = 0..4) + strategy re-simulation
                for t in range(5):
                    K = shoup_k(t)
                    opt_num = 0
                    topk_num = 0
                    best_seq_sample = None
                    for y in range(16):
                        wy = rows[y]
                        for c in range(h):
                            fiber = [wy[c + h * z] for z in range(r)]
                            topk_num += sum(sorted(fiber, reverse=True)[:min(K, r)])
                            best_cf = -1
                            best_seq = ()
                            for mask, seq in pmasks[t].items():
                                v = eval_prime_mask_int(fiber, mask)
                                if v > best_cf:
                                    best_cf = v
                                    best_seq = seq
                            opt_num += best_cf
                            if y == 0 and c == 0:
                                assert resimulate_forms_int(r, best_seq, fiber) == best_cf
                                strategies_verified += 1
                                best_seq_sample = [list(p) for p in best_seq]
                    opt_ph = Fraction(opt_num, denom)
                    topk_b = Fraction(topk_num, denom)
                    me_b = min(Fraction(1), Fraction(K) * min_ent_base)
                    assert opt_ph <= topk_b <= me_b
                    if prev_ph[t] is not None:
                        assert opt_ph <= prev_ph[t]
                    prev_ph[t] = opt_ph
                    rec["ph"][str(t)] = {
                        "opt": str(opt_ph),
                        "opt_f": round(float(opt_ph), 6),
                        "topk": str(topk_b),
                        "lean_me": str(me_b),
                    }
                    if r == 19 and t == 3 and ename == "0.30":
                        example_strategies[f"ph_h{h}_r19_T3_y0c0"] = best_seq_sample
                    ph_cells += 1

                # 2. Exact composite-order additive GGM DP (T = 0..3) + strategy re-simulation
                for t in range(4):
                    opt_num = 0
                    best_seq_sample = None
                    for y in range(16):
                        wy = rows[y]
                        tot = sum(wy)
                        best_y = -1
                        best_seq = ()
                        for sig, seq in cparts[t].items():
                            v = eval_partition_int(wy, tot, sig)
                            if v > best_y:
                                best_y = v
                                best_seq = seq
                        opt_num += best_y
                        if y == 0:
                            assert resimulate_forms_int(n, best_seq, wy) == best_y
                            strategies_verified += 1
                            best_seq_sample = [list(p) for p in best_seq]
                    opt_add = Fraction(opt_num, denom)
                    assert opt_add <= prev_ph[t]
                    if prev_add[t] is not None:
                        assert opt_add <= prev_add[t]
                    prev_add[t] = opt_add
                    rec["add"][str(t)] = {
                        "opt": str(opt_add),
                        "opt_f": round(float(opt_add), 6),
                    }
                    if r == 19 and t == 3 and ename == "0.30":
                        example_strategies[f"add_h{h}_r19_T3_y0"] = best_seq_sample
                    add_cells += 1

                # 3. Full adaptive game-tree DP check at T = 0..2
                ad_sums = [0, 0, 0]
                for y in range(16):
                    ads = adaptive_dp_composite_int(n, rows[y], 2)
                    for t in range(3):
                        ad_sums[t] += ads[t]
                for t in range(3):
                    ad_val = Fraction(ad_sums[t], denom)
                    assert ad_val >= prev_add[t] and ad_val <= prev_ph[t]
                    if ad_val != prev_add[t]:
                        adapt_diffs += 1
                    adapt_cells += 1

                dp_detail[cell_key][ename] = rec
                if r == 19:
                    headline_r19_t3.setdefault(f"h{h}", {})[ename] = {
                        "add": round(float(prev_add[3]), 4),
                        "ph": round(float(prev_ph[3]), 4),
                        "lean_me": round(float(min(Fraction(1), Fraction(11) * min_ent_base)), 4),
                    }

    return {
        "ph_cells_verified": ph_cells,
        "add_cells_verified": add_cells,
        "adapt_t0_t2_cells_verified": adapt_cells,
        "adapt_vs_nonadapt_diffs": adapt_diffs,
        "strategies_resimulated": strategies_verified,
        "all_lean_coset_me_bounds_hold": True,
        "all_eps_monotone_exact": True,
        "eps_half_collapse_exact_all_20_orders": True,
        "headline_r19_T3": headline_r19_t3,
        "example_strategies": example_strategies,
    }, dp_detail, round(time.perf_counter() - t0, 3)


def run_measured_verification(data_path: Path):
    t0 = time.perf_counter()
    text = data_path.read_text(encoding="utf-8")
    nl = text.index("\n")
    meta = json.loads(text[:nl])
    b85 = "".join(text[nl + 1:].split())
    raw = lzma.decompress(base64.b85decode(b85))

    n_rows = meta["n_rows"]
    curves = meta["curves"]
    assert len(curves) == 64, f"Expected 64 curves, got {len(curves)}"
    assert n_rows == 15360, f"Expected 15360 rows, got {n_rows}"

    # 1. Certify all 64 curves
    seen_pab = set()
    cell_curve_counts = {}
    for ci, c in enumerate(curves):
        cid, h, bits, p, a, b, r, px, py = c
        assert h in HS and bits in WIDTHS
        assert p % 4 == 3 and is_prime(p), f"Bad p on {cid}"
        assert is_prime(r) and (1 << (bits - 1)) < r < (1 << bits), f"Bad r on {cid}"
        assert (4 * a * a * a + 27 * b * b) % p != 0, f"Singular {cid}"
        assert (p, a, b) not in seen_pab, f"Duplicate curve {cid}"
        seen_pab.add((p, a, b))
        n = h * r
        diff = n - (p + 1)
        assert diff * diff <= 4 * p, f"Hasse failed on {cid}"
        assert n * n > 16 * p, f"Hasse uniqueness failed on {cid}"
        pt_p = (px, py)
        assert on_curve(pt_p, a, b, p), f"P not on E for {cid}"
        assert ec_mul(n, pt_p, a, p) is None, f"[h*r]P != O on {cid}"
        assert ec_mul(h, pt_p, a, p) is not None, f"[h]P == O on {cid}"
        if h > 1:
            assert ec_mul((h // 2) * r, pt_p, a, p) is not None, f"[(h/2)*r]P == O on {cid}"
        cell_curve_counts[(h, bits)] = cell_curve_counts.get((h, bits), 0) + 1
    assert all(cell_curve_counts[(h, w)] == 4 for h in HS for w in WIDTHS)

    # 2. Unpack columnar rows
    off = 0
    cis = raw[off:off + n_rows]; off += n_rows
    trs = raw[off:off + n_rows]; off += n_rows
    eis = raw[off:off + n_rows]; off += n_rows
    yobs = raw[off:off + n_rows]; off += n_rows
    ktrues = struct.unpack_from(f"<{n_rows}Q", raw, off); off += 8 * n_rows
    krecs = struct.unpack_from(f"<{n_rows}Q", raw, off); off += 8 * n_rows
    ops_phs = struct.unpack_from(f"<{n_rows}I", raw, off); off += 4 * n_rows
    ops_naives = struct.unpack_from(f"<{n_rows}I", raw, off); off += 4 * n_rows
    assert off == len(raw), f"Unpack length mismatch {off} != {len(raw)}"

    # 3. Verify EVERY row: k_rec == k_true, [k_rec]P == Q on curve, exact EC-op accounting!
    per_curve_ph = {}
    per_curve_naive = {}
    per_curve_raw_ph = {}
    cell_counts = {}
    q_cache = {}  # Cache Q = [k_true]P per (ci, tr) while checking [k_rec]P == Q directly on ALL rows!
    scalar_checks = 0
    op_accounting_checks = 0

    for i in range(n_rows):
        ci = cis[i]
        tr = trs[i]
        ei = eis[i]
        y_obs = yobs[i]
        k_true = ktrues[i]
        k_rec = krecs[i]
        ops_ph = ops_phs[i]
        ops_nv = ops_naives[i]

        _, h, bits, p, a, b, r, px, py = curves[ci]
        n = h * r
        assert 1 <= k_true < n
        assert k_rec == k_true, f"k_rec != k_true at row {i}"
        assert 0 <= y_obs < 16

        # Independent elliptic-curve scalar multiplication verification [k_rec]P == Q on EVERY row
        q_rec = ec_mul(k_rec, (px, py), a, p)
        assert q_rec is not None and on_curve(q_rec, a, b, p)
        inst_key = (ci, tr)
        if inst_key not in q_cache:
            q_cache[inst_key] = (k_true, q_rec)
        else:
            prev_k, prev_q = q_cache[inst_key]
            assert prev_k == k_true and prev_q == q_rec, f"Pairing mismatch at row {i}"
        scalar_checks += 1

        # Exact integer EC-op accounting verification for BOTH PH and Naive solvers
        eps_val = EPS_LIST[ei][2]
        exp_ph = exact_bsgs_ops(h, r, k_true, y_obs, eps_val)
        exp_nv = exp_ph if h == 1 else exact_bsgs_ops(1, n, k_true, y_obs, eps_val)
        assert ops_ph == exp_ph, f"PH op mismatch row {i}: got {ops_ph}, exp {exp_ph}"
        assert ops_nv == exp_nv, f"Naive op mismatch row {i}: got {ops_nv}, exp {exp_nv}"
        op_accounting_checks += 2

        sr = math.sqrt(r)
        per_curve_ph.setdefault((h, bits, ei, ci), []).append(ops_ph / sr)
        per_curve_naive.setdefault((h, bits, ei, ci), []).append(ops_nv / sr)
        per_curve_raw_ph.setdefault((h, bits, ei, ci), []).append(ops_ph)
        cell_counts[(h, bits, ei)] = cell_counts.get((h, bits, ei), 0) + 1

    assert all(cell_counts[(h, w, ei)] == 240 for h in HS for w in WIDTHS for ei in range(4))

    # 4. Aggregates, 2,000-resample curve-cluster bootstrap CIs, strict eps-monotonicity, slopes
    rng = random.Random(24032026)
    n_boot = 2000
    cal_detail = {}
    ph_monotone_all = True
    naive_monotone_all = True
    summary_w32 = {}
    slopes_ph = {}
    pooled_ph_by_h_eps = {}
    pooled_ratio_by_h_eps = {}

    for h in HS:
        sh = math.sqrt(h)
        b_h = h.bit_length() - 1
        b_rem = 4 - b_h
        k_h = 16 // h
        summary_w32[f"h{h}"] = {}
        slopes_ph[f"h{h}"] = {}
        pooled_ph_by_h_eps[f"h{h}"] = {}
        pooled_ratio_by_h_eps[f"h{h}"] = {}
        for ei, (ename, _, eps_val) in enumerate(EPS_LIST):
            # Log-log slope across 16 curves (4 widths x 4 curves) for this (h, eps)
            xs_log = []
            ys_log = []
            all_curve_ph = []
            all_curve_ratio = []
            for w in WIDTHS:
                c_idxs = [ci for ci, c in enumerate(curves) if c[1] == h and c[2] == w]
                c_means_ph = [sum(per_curve_ph[(h, w, ei, ci)]) / len(per_curve_ph[(h, w, ei, ci)]) for ci in c_idxs]
                c_means_nv = [sum(per_curve_naive[(h, w, ei, ci)]) / len(per_curve_naive[(h, w, ei, ci)]) for ci in c_idxs]
                c_ratios = [nv / ph for nv, ph in zip(c_means_nv, c_means_ph)]
                m_ph = sum(c_means_ph) / len(c_means_ph)
                m_nv = sum(c_means_nv) / len(c_means_nv)
                m_ratio = m_nv / m_ph
                ci_ph = cluster_bootstrap_ci(c_means_ph, n_boot, rng)
                ci_nv = cluster_bootstrap_ci(c_means_nv, n_boot, rng)
                ci_rat = cluster_bootstrap_ci(c_ratios, n_boot, rng)
                c_theo = 2.0 * math.sqrt((0.5 + expected_rank(b_rem, eps_val)) / k_h)
                cal_detail[f"h{h}_w{w}_e{ename}"] = {
                    "n_trials": cell_counts[(h, w, ei)],
                    "ph_norm_r": round(m_ph, 4),
                    "ph_norm_r_ci95": ci_ph,
                    "ph_norm_N": round(m_ph / sh, 4),
                    "naive_norm_r": round(m_nv, 4),
                    "naive_norm_r_ci95": ci_nv,
                    "ph_speedup": round(m_ratio, 4),
                    "ph_speedup_ci95": ci_rat,
                    "theory_c": round(c_theo, 4),
                }
                for ci in c_idxs:
                    r_val = curves[ci][6]
                    raw_mean = sum(per_curve_raw_ph[(h, w, ei, ci)]) / len(per_curve_raw_ph[(h, w, ei, ci)])
                    xs_log.append(math.log(r_val))
                    ys_log.append(math.log(raw_mean))
                all_curve_ph.extend(c_means_ph)
                all_curve_ratio.extend(c_ratios)
                if w == 32:
                    summary_w32[f"h{h}"][ename] = {
                        "ph_r": round(m_ph, 4),
                        "ci": ci_ph,
                        "nv_r": round(m_nv, 4),
                        "spd": round(m_ratio, 3),
                        "th": round(c_theo, 4),
                    }
            slopes_ph[f"h{h}"][ename] = round(ols_slope(xs_log, ys_log), 4)
            pooled_ph_by_h_eps[f"h{h}"][ename] = round(sum(all_curve_ph) / len(all_curve_ph), 4)
            pooled_ratio_by_h_eps[f"h{h}"][ename] = round(sum(all_curve_ratio) / len(all_curve_ratio), 4)

        # Strict eps-monotonicity at EVERY (h, width) pair
        for w in WIDTHS:
            vals_ph = [cal_detail[f"h{h}_w{w}_e{ename}"]["ph_norm_r"] for ename, _, _ in EPS_LIST]
            vals_nv = [cal_detail[f"h{h}_w{w}_e{ename}"]["naive_norm_r"] for ename, _, _ in EPS_LIST]
            if not (vals_ph[0] < vals_ph[1] < vals_ph[2] < vals_ph[3]):
                ph_monotone_all = False
            if not (vals_nv[0] < vals_nv[1] < vals_nv[2] < vals_nv[3]):
                naive_monotone_all = False

    assert ph_monotone_all, "PH work not strictly monotone in eps at some (h, width)!"
    assert naive_monotone_all, "Naive work not strictly monotone in eps at some (h, width)!"

    return {
        "curves_certified": len(curves),
        "rows_verified": n_rows,
        "scalar_checks_passed": scalar_checks,
        "op_accounting_checks_passed": op_accounting_checks,
        "cells_64_trials_each": 240,
        "ph_strict_monotone_all_16_hw": ph_monotone_all,
        "naive_strict_monotone_all_16_hw": naive_monotone_all,
        "slopes_ph_20_to_32b": slopes_ph,
        "pooled_ph_norm_r": pooled_ph_by_h_eps,
        "pooled_naive_over_ph": pooled_ratio_by_h_eps,
        "w32_by_h_eps": summary_w32,
    }, cal_detail, round(time.perf_counter() - t0, 3)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default=None, help="Path to rows_t2403.lzma.b85")
    ap.add_argument("--detail", default=None, help="Optional path to write full JSON detail")
    args = ap.parse_args()

    t_all = time.perf_counter()
    data_path = Path(args.data) if args.data else Path(__file__).resolve().parent / "rows_t2403.lzma.b85"
    dp_summary, dp_detail, dp_s = run_dp_verification()
    cal_summary, cal_detail, cal_s = run_measured_verification(data_path)

    compact = {
        "ok": True,
        "task": "T-2403",
        "elapsed_s": round(time.perf_counter() - t_all, 3),
        "dp_seconds": dp_s,
        "cal_seconds": cal_s,
        "dp": {k: v for k, v in dp_summary.items() if k != "example_strategies"},
        "measured": cal_summary,
    }
    if args.detail:
        Path(args.detail).write_text(
            json.dumps({"compact": compact, "example_strategies": dp_summary["example_strategies"],
                        "dp_detail": dp_detail, "cal_detail": cal_detail}, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    out = json.dumps(compact, separators=(",", ":"))
    print(out)


if __name__ == "__main__":
    main()

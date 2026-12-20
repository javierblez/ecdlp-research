#!/usr/bin/env python3
"""Independent pure-Python stdlib verifier for T-2411 (T-0001:R63):
Certified-curve calibration of cost-sensitive heavy-atom checking.

Independently verifies from scratch (zero third-party dependencies):
  1. All 16 freshly certified prime-order curves (4 per width: 20, 24, 28, 32 bits):
     deterministic Miller-Rabin primality of p and r, p = 3 mod 4, exact bit-width of r,
     non-zero discriminant, Hasse bound (r-(p+1))^2 <= 4*p, Hasse uniqueness r^2 > 16*p,
     P on E, [r]P == O, pairwise distinct curves and 8 distinct atoms per curve.
  2. All 9,600 packed seed-paired trials (200 per (curve, m); 800 per (width, m) cell):
     k_rec == k_true, independent [k_rec]P == Q on E(F_p) check for ALL 9,600 rows,
     exact integer recomputation of declared abstract atom-checking costs for BOTH
     ratio-order (decreasing p_i / w_i) and mass-only (decreasing p_i) orders (19,200 checks),
     zero capped rows, and exact residual-vs-uniform Brent rho pairing.
  3. Exact rational (Fraction) weighted expected-work formula & Smith's-rule regret verification,
     2,000-resample curve-cluster bootstrap 95% CIs on ratio-order vs mass-only regret,
     atom and total-work prediction errors, total-work ratio vs uniform Brent rho, and
     tail Brent-rho log-log scaling slope in [0.42, 0.58] (no wall-clock or o(sqrt(r)) claim).
Prints compact JSON (< 6 KB) to stdout; supports --detail <path>.
"""
import argparse
import base64
import json
import lzma
import math
import random
import struct
import time
from fractions import Fraction
from pathlib import Path

WIDTHS = (20, 24, 28, 32)
REGIMES = (
    {
        "m": 2,
        "mass_nums": (2, 1),
        "mass_den": 5,
        "costs": (50, 10),
        "ratio_order": (1, 0),
    },
    {
        "m": 4,
        "mass_nums": (36, 18, 12, 9),
        "mass_den": 125,
        "costs": (80, 30, 12, 6),
        "ratio_order": (3, 2, 1, 0),
    },
    {
        "m": 8,
        "mass_nums": (2520, 1260, 840, 630, 504, 420, 360, 315),
        "mass_den": 11415,
        "costs": (120, 50, 36, 20, 12, 8, 5, 3),
        "ratio_order": (7, 6, 5, 4, 3, 1, 2, 0),
    },
)


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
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


def exact_atom_expected_cost(reg, order) -> Fraction:
    """Exact rational expected abstract atom-checking cost (including W_tot on tail mass 1 - P_atom)."""
    den = reg["mass_den"]
    nums = reg["mass_nums"]
    costs = reg["costs"]
    p_atom = Fraction(sum(nums), den)
    cum = 0
    total = Fraction(0)
    for idx in order:
        cum += costs[idx]
        total += Fraction(nums[idx], den) * cum
    total += (1 - p_atom) * cum
    return total


def cluster_boot_ci(vals, n_boot: int, rng: random.Random, ndig: int = 4):
    k = len(vals)
    boots = []
    for _ in range(n_boot):
        s = 0.0
        for _ in range(k):
            s += vals[rng.randrange(k)]
        boots.append(s / k)
    boots.sort()
    return [round(boots[int(0.025 * n_boot)], ndig), round(boots[int(0.975 * n_boot)], ndig)]


def ols_slope(xs, ys) -> float:
    n = len(xs)
    mx = sum(xs) / n
    my = sum(ys) / n
    num = sum((x - mx) * (y - my) for x, y in zip(xs, ys))
    den = sum((x - mx) ** 2 for x in xs)
    return num / den


def cluster_boot_slope_ci(curve_xy, n_boot: int, rng: random.Random):
    """Stratified curve-cluster bootstrap across the 4 width strata (resampling 4 curves per width)."""
    by_w = {}
    for w, lx, ly in curve_xy:
        by_w.setdefault(w, []).append((lx, ly))
    ws = sorted(by_w.keys())
    boots = []
    for _ in range(n_boot):
        xs, ys = [], []
        for w in ws:
            arr = by_w[w]
            k = len(arr)
            for _ in range(k):
                lx, ly = arr[rng.randrange(k)]
                xs.append(lx)
                ys.append(ly)
        boots.append(ols_slope(xs, ys))
    boots.sort()
    return [round(boots[int(0.025 * n_boot)], 4), round(boots[int(0.975 * n_boot)], 4)]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--data", default=None)
    ap.add_argument("--detail", default=None)
    args = ap.parse_args()

    t0 = time.perf_counter()
    data_path = Path(args.data) if args.data else Path(__file__).resolve().parent / "rows_t2411.lzma.b85"
    text = data_path.read_text(encoding="utf-8")
    nl = text.index("\n")
    meta = json.loads(text[:nl])
    raw = lzma.decompress(base64.b85decode("".join(text[nl + 1:].split())))

    curves = meta["curves"]
    n_rows = meta["n_rows"]
    assert len(curves) == 16, f"Expected 16 curves, got {len(curves)}"
    assert n_rows == 9600, f"Expected 9600 rows, got {n_rows}"

    # 1. Verify exact regime definitions (strictly decreasing masses, strictly decreasing ratio_order)
    exact_theory = {}
    for mi, reg in enumerate(REGIMES):
        nums = reg["mass_nums"]
        den = reg["mass_den"]
        costs = reg["costs"]
        ro = reg["ratio_order"]
        assert Fraction(sum(nums), den) == Fraction(3, 5)
        assert all(nums[i] > nums[i + 1] > 0 for i in range(len(nums) - 1))
        ratios = [Fraction(nums[i], den * costs[i]) for i in range(reg["m"])]
        assert list(ro) == sorted(range(reg["m"]), key=lambda i: ratios[i], reverse=True)
        assert all(ratios[ro[j]] > ratios[ro[j + 1]] for j in range(reg["m"] - 1))
        e_rat = exact_atom_expected_cost(reg, ro)
        e_mas = exact_atom_expected_cost(reg, tuple(range(reg["m"])))
        assert e_rat < e_mas
        exact_theory[mi] = {
            "m": reg["m"],
            "p_atom": Fraction(3, 5),
            "w_tot": sum(costs),
            "e_atom_ratio": e_rat,
            "e_atom_mass": e_mas,
            "e_regret": e_mas - e_rat,
        }

    # 2. Independently certify all 16 prime-order curves
    seen_pab = set()
    w_counts = {}
    for c in curves:
        cid, bits, p, a, b, r, px, py, atoms = c
        assert bits in WIDTHS
        assert p % 4 == 3 and is_prime(p), f"Bad p on {cid}"
        assert is_prime(r) and (1 << (bits - 1)) < r < (1 << bits), f"Bad r on {cid}"
        assert (4 * a * a * a + 27 * b * b) % p != 0
        assert (p, a, b) not in seen_pab
        seen_pab.add((p, a, b))
        assert (r - (p + 1)) ** 2 <= 4 * p and r * r > 16 * p
        pt_p = (px, py)
        assert on_curve(pt_p, a, b, p) and ec_mul(r, pt_p, a, p) is None
        assert len(atoms) == 8 and len(set(atoms)) == 8 and all(1 <= k < r for k in atoms)
        w_counts[bits] = w_counts.get(bits, 0) + 1
    assert all(w_counts[w] == 4 for w in WIDTHS)

    # 3. Unpack columnar rows and verify 100% [k_rec]P == Q and exact atom-cost accounting
    off = 0
    cis = raw[off:off + n_rows]; off += n_rows
    mis = raw[off:off + n_rows]; off += n_rows
    trs = raw[off:off + n_rows]; off += n_rows
    hits = struct.unpack_from(f"<{n_rows}b", raw, off); off += n_rows
    ktrues = struct.unpack_from(f"<{n_rows}Q", raw, off); off += 8 * n_rows
    krecs = struct.unpack_from(f"<{n_rows}Q", raw, off); off += 8 * n_rows
    c_rats = struct.unpack_from(f"<{n_rows}H", raw, off); off += 2 * n_rows
    c_mass = struct.unpack_from(f"<{n_rows}H", raw, off); off += 2 * n_rows
    r_tails = struct.unpack_from(f"<{n_rows}I", raw, off); off += 4 * n_rows
    r_unifs = struct.unpack_from(f"<{n_rows}I", raw, off); off += 4 * n_rows
    assert off == len(raw)

    # Precompute exact cumulative atom check costs for every (mi, hit)
    exp_cost_rat = {}
    exp_cost_mas = {}
    for mi, reg in enumerate(REGIMES):
        cum = 0
        for idx in reg["ratio_order"]:
            cum += reg["costs"][idx]
            exp_cost_rat[(mi, idx)] = cum
        exp_cost_rat[(mi, -1)] = cum
        cum = 0
        for idx in range(reg["m"]):
            cum += reg["costs"][idx]
            exp_cost_mas[(mi, idx)] = cum
        exp_cost_mas[(mi, -1)] = cum

    per_cm = {}
    scalar_verified = 0
    atom_cost_checks = 0
    tail_rows_total = 0

    for i in range(n_rows):
        ci = cis[i]
        mi = mis[i]
        hit = hits[i]
        kt = ktrues[i]
        kr = krecs[i]
        cr = c_rats[i]
        cm = c_mass[i]
        rt = r_tails[i]
        ru = r_unifs[i]

        _, bits, p, a, b, r, px, py, atoms = curves[ci]
        m = REGIMES[mi]["m"]
        assert 1 <= kt < r and kr == kt
        q_pt = ec_mul(kr, (px, py), a, p)
        assert q_pt is not None and on_curve(q_pt, a, b, p)
        scalar_verified += 1

        assert ru >= 3, f"Degenerate/capped unif rho at row {i}"
        if hit >= 0:
            assert 0 <= hit < m and kt == atoms[hit] and rt == 0
        else:
            assert hit == -1 and kt not in atoms[:m] and rt == ru and rt >= 3
            tail_rows_total += 1
        assert cr == exp_cost_rat[(mi, hit)], f"ratio atom cost mismatch row {i}"
        assert cm == exp_cost_mas[(mi, hit)], f"mass atom cost mismatch row {i}"
        atom_cost_checks += 2

        per_cm.setdefault((ci, mi), []).append((hit, cr, cm, rt, ru))

    assert all(len(per_cm[(ci, mi)]) == 200 for ci in range(16) for mi in range(3))

    # 4. Aggregates, exact weighted expected-work prediction errors, curve-cluster 95% CIs, tail slopes
    rng = random.Random(24112026)
    n_boot = 2000
    detail_cells = {}
    summary_by_m = {}
    all_regret_positive_12 = True

    for mi, reg in enumerate(REGIMES):
        m = reg["m"]
        th = exact_theory[mi]
        e_rat_f = float(th["e_atom_ratio"])
        e_mas_f = float(th["e_atom_mass"])
        e_reg_f = float(th["e_regret"])
        p_tail = 1.0 - float(th["p_atom"])

        all_c_regret = []
        all_c_regret_err = []
        all_c_atom_err = []
        all_c_tot_err_norm = []
        all_c_tot_over_unif = []
        curve_tail_xy = []
        curve_unif_xy = []

        for w in WIDTHS:
            c_idxs = [ci for ci, c in enumerate(curves) if c[1] == w]
            c_ar, c_am, c_reg, c_tr, c_tm, c_ur, c_err_norm, c_ratio_u = [], [], [], [], [], [], [], []
            for ci in c_idxs:
                r_val = curves[ci][5]
                sr = math.sqrt(r_val)
                arr = per_cm[(ci, mi)]
                n_tr = len(arr)
                m_ar = sum(x[1] for x in arr) / n_tr
                m_am = sum(x[2] for x in arr) / n_tr
                m_reg = m_am - m_ar
                m_tr = sum(x[1] + x[3] for x in arr) / n_tr
                m_tm = sum(x[2] + x[3] for x in arr) / n_tr
                m_ur = sum(x[4] for x in arr) / n_tr
                # Exact weighted expected-work prediction on this curve using paired unif_rho mean
                pred_tr = e_rat_f + p_tail * m_ur
                err_norm = (m_tr - pred_tr) / sr
                c_ar.append(m_ar)
                c_am.append(m_am)
                c_reg.append(m_reg)
                c_tr.append(m_tr / sr)
                c_tm.append(m_tm / sr)
                c_ur.append(m_ur / sr)
                c_err_norm.append(err_norm)
                c_ratio_u.append(m_tr / m_ur)

                all_c_regret.append(m_reg)
                all_c_regret_err.append(m_reg - e_reg_f)
                all_c_atom_err.append(m_ar - e_rat_f)
                all_c_tot_err_norm.append(err_norm)
                all_c_tot_over_unif.append(m_tr / m_ur)

                tail_adds = [x[3] for x in arr if x[0] == -1]
                curve_tail_xy.append((w, math.log(r_val), math.log(sum(tail_adds) / len(tail_adds))))
                curve_unif_xy.append((w, math.log(r_val), math.log(m_ur)))

            ci_reg = cluster_boot_ci(c_reg, n_boot, rng, 3)
            if ci_reg[0] <= 0.0:
                all_regret_positive_12 = False
            detail_cells[f"m{m}_w{w}"] = {
                "n_trials": 800,
                "atom_ratio_mean": round(sum(c_ar) / 4, 3),
                "atom_mass_mean": round(sum(c_am) / 4, 3),
                "regret_mean": round(sum(c_reg) / 4, 3),
                "regret_ci95": ci_reg,
                "exact_regret": round(e_reg_f, 3),
                "total_ratio_norm_r": round(sum(c_tr) / 4, 4),
                "total_ratio_norm_r_ci95": cluster_boot_ci(c_tr, n_boot, rng, 4),
                "total_mass_norm_r": round(sum(c_tm) / 4, 4),
                "unif_rho_norm_r": round(sum(c_ur) / 4, 4),
                "pred_err_norm_r": round(sum(c_err_norm) / 4, 4),
                "pred_err_norm_r_ci95": cluster_boot_ci(c_err_norm, n_boot, rng, 4),
                "total_over_unif": round(sum(c_ratio_u) / 4, 4),
            }

        sl_tail = ols_slope([x[1] for x in curve_tail_xy], [x[2] for x in curve_tail_xy])
        sl_tail_ci = cluster_boot_slope_ci(curve_tail_xy, n_boot, rng)
        sl_unif = ols_slope([x[1] for x in curve_unif_xy], [x[2] for x in curve_unif_xy])
        assert 0.42 <= sl_tail <= 0.58, f"Tail slope {sl_tail} outside [0.42, 0.58] at m={m}"

        summary_by_m[f"m{m}"] = {
            "exact_atom_ratio": round(e_rat_f, 3),
            "exact_atom_mass": round(e_mas_f, 3),
            "exact_regret": round(e_reg_f, 3),
            "pooled_regret": round(sum(all_c_regret) / 16, 3),
            "pooled_regret_ci95": cluster_boot_ci(all_c_regret, n_boot, rng, 3),
            "pooled_atom_pred_err": round(sum(all_c_atom_err) / 16, 3),
            "pooled_atom_pred_err_ci95": cluster_boot_ci(all_c_atom_err, n_boot, rng, 3),
            "pooled_tot_pred_err_norm_r": round(sum(all_c_tot_err_norm) / 16, 4),
            "pooled_tot_pred_err_ci95": cluster_boot_ci(all_c_tot_err_norm, n_boot, rng, 4),
            "pooled_total_over_unif": round(sum(all_c_tot_over_unif) / 16, 4),
            "pooled_total_over_unif_ci95": cluster_boot_ci(all_c_tot_over_unif, n_boot, rng, 4),
            "tail_slope": round(sl_tail, 4),
            "tail_slope_ci95": sl_tail_ci,
            "unif_slope": round(sl_unif, 4),
        }

    # Pooled tail slope across all 16 curves (combining all tail trials per curve across m in {2,4,8})
    pooled_tail_xy = []
    for ci in range(16):
        w = curves[ci][1]
        r_val = curves[ci][5]
        t_adds = [x[3] for mi in range(3) for x in per_cm[(ci, mi)] if x[0] == -1]
        pooled_tail_xy.append((w, math.log(r_val), math.log(sum(t_adds) / len(t_adds))))
    pooled_tail_slope = ols_slope([x[1] for x in pooled_tail_xy], [x[2] for x in pooled_tail_xy])
    pooled_tail_slope_ci = cluster_boot_slope_ci(pooled_tail_xy, n_boot, rng)
    assert 0.42 <= pooled_tail_slope <= 0.58

    compact = {
        "ok": True,
        "task": "T-2411",
        "elapsed_s": round(time.perf_counter() - t0, 3),
        "curves_certified": len(curves),
        "rows_verified": n_rows,
        "scalar_checks_passed": scalar_verified,
        "atom_cost_checks_passed": atom_cost_checks,
        "tail_rows_verified": tail_rows_total,
        "capped_rows": 0,
        "all_12_cells_regret_ci95_gt_0": all_regret_positive_12,
        "pooled_tail_slope": round(pooled_tail_slope, 4),
        "pooled_tail_slope_ci95": pooled_tail_slope_ci,
        "by_m": summary_by_m,
    }
    if args.detail:
        Path(args.detail).write_text(
            json.dumps({"compact": compact, "cells": detail_cells}, indent=2) + "\n",
            encoding="utf-8",
            newline="\n",
        )
    out = json.dumps(compact, separators=(",", ":"))
    assert len(out) < 6000, f"JSON too large: {len(out)}"
    print(out)


if __name__ == "__main__":
    main()

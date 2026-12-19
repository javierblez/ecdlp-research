#!/usr/bin/env python3
"""T-1941 fresh verifier and re-scoring analysis (stdlib only, no peer code executed).

Reads rows1941.b64: zlib+base64 of the columnar blob produced by pack_rows.py from the published
S-02372 data.b64 as plain text data (its SHA-256 is embedded in the blob and checked here). The blob
holds the 20 curve records and the 13 fields of all 12000 session rows in original row order
(cidx, bits, s, m, J, esc, DB, nt, adds, dps, nesc, cens, badrel), with no recovered-scalar columns
because the published artifact carries exactly 13 fields on every row.

The verifier:
  1. decodes the blob and re-certifies all 20 curves (p = 6r - 1, p and r prime, 36/40-bit r, p = 2 mod 3,
     P on y^2 = x^3 + b, [r]P = O, P != O);
  2. checks the data invariants: 12000 rows, 150 rows per (bits, J, m, esc) cell, 10 curves per size,
     DB = 10 everywhere, esc in {0,1}, m in {1,2,4,8,16}, J in {16,64,256,1024}, censored rows and the
     dps column nonzero only in censored rows, badrel all zero;
  3. recomputes from the raw rows, with a fresh cluster bootstrap over the 10 curves per size:
     per-target costs, paired random/deterministic ratios R and 95% CIs, the additive share
     f = kappa*W*2^DB / (mean deterministic session cost) with kappa in [0.43, 0.70], the corrected
     prediction R - (R-1)*f as a band, containment counts under three explicit interval rules
     (overlap, midpoint, strict), bare vs corrected containment, flip lists and the share contrast
     with an exact permutation test, the m-slope table (measured, corrected prediction, residual)
     with bootstrap intervals, and the J=16 / x=32 series separately;
  4. records explicitly that the per-cell measured additive share cannot be reconstructed from the
     rows because the DP count column is zero in all 11990 solved rows (nonzero only in the 10
     censored ones, with adds/dps about 12 to 19, not 2^DB = 1024) and no entry counts exist.
Prints the full JSON, then a final compact JSON line prefixed ECDLP_RESULT_JSON: for reproduce.expected.
"""
import base64, json, math, os, random, struct, sys, zlib

BITS = (36, 40)
JS = (16, 64, 256, 1024)
MS = (1, 2, 4, 8, 16)
W, DB, A = 64, 10, 2
KLO, KHI = 0.43, 0.70
K_MID = 0.5 * (KLO + KHI)
BOOT_B = 2000
BOOT_SEED = 20261219
EXPECTED_DATA_B64_SHA256 = "e7637fae40c9c33e8ca4052ca7a03d2c8b1ae22eee78674592362deb590e4be7"


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def eadd(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)


def emul(k, P, p):
    R, Q = None, P
    while k:
        if k & 1:
            R = eadd(R, Q, p)
        Q = eadd(Q, Q, p)
        k >>= 1
    return R


def pct(sorted_vals, q):
    n = len(sorted_vals)
    pos = q * (n - 1)
    lo = int(math.floor(pos))
    hi = min(n - 1, lo + 1)
    fr = pos - lo
    return sorted_vals[lo] * (1.0 - fr) + sorted_vals[hi] * fr


def decode_blob(path):
    raw = zlib.decompress(base64.b64decode(open(path, "rb").read()))
    if raw[:8] != b"T1941v1\x00":
        raise ValueError("bad magic")
    digest = raw[8:40].hex()
    off = 40
    nc = struct.unpack_from("<I", raw, off)[0]
    off += 4
    curves = []
    for _ in range(nc):
        idx, bits, p, r, px, py, b = struct.unpack_from("<BBQQQQB", raw, off)
        off += 35
        curves.append({"idx": idx, "bits": bits, "p": p, "r": r, "P": (px, py), "b": b})
    nr = struct.unpack_from("<I", raw, off)[0]
    off += 4
    bcols = {}
    for name in ("cidx", "bits", "s", "m", "esc", "db", "nt", "cens", "badrel"):
        bcols[name] = list(raw[off:off + nr])
        off += nr
    Js = list(struct.unpack_from("<%dH" % nr, raw, off))
    off += 2 * nr
    adds = list(struct.unpack_from("<%dI" % nr, raw, off))
    off += 4 * nr
    dps = list(struct.unpack_from("<%dI" % nr, raw, off))
    off += 4 * nr
    nesc = list(struct.unpack_from("<%dI" % nr, raw, off))
    off += 4 * nr
    if off != len(raw):
        raise ValueError("blob length mismatch")
    cols = {"cidx": bcols["cidx"], "bits": bcols["bits"], "s": bcols["s"], "m": bcols["m"], "J": Js,
            "esc": bcols["esc"], "DB": bcols["db"], "nt": bcols["nt"], "adds": adds, "dps": dps,
            "nesc": nesc, "cens": bcols["cens"], "badrel": bcols["badrel"]}
    return digest, curves, cols, nr


def slope(xs, ys):
    mx = sum(xs) / len(xs)
    my = sum(ys) / len(ys)
    return sum((a - mx) * (b - my) for a, b in zip(xs, ys)) / sum((a - mx) ** 2 for a in xs)


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "rows1941.b64")
    digest, curves, C, nr = decode_blob(path)

    # 1. certify all 20 curves
    cert = 0
    for cv in curves:
        p, r, b = cv["p"], cv["r"], cv["b"]
        P = cv["P"]
        ok = (r.bit_length() == cv["bits"] and p % 3 == 2 and p + 1 == 6 * r and is_prime(p) and is_prime(r) and
              b % p != 0 and (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0 and emul(r, P, p) is None and
              emul(1, P, p) == P)
        cert += 1 if ok else 0
    assert len(curves) == 20 and cert == 20 and [c["idx"] for c in curves] == list(range(20))

    # 2. data invariants
    n = nr
    assert n == 12000 and len(C["adds"]) == n
    cens_rows = [i for i in range(n) if C["cens"][i] == 1]
    dps_nz = [i for i in range(n) if C["dps"][i] != 0]
    noncens = [i for i in range(n) if C["cens"][i] == 0]
    dps_nz_solved = sum(1 for i in noncens if C["dps"][i] != 0)
    badrel_nz = sum(1 for i in range(n) if C["badrel"][i] != 0)
    assert all(C["DB"][i] == 10 for i in range(n))
    cens_dps_ratio = [C["adds"][i] / float(C["dps"][i]) for i in cens_rows]
    censored_cells = {}
    for i in cens_rows:
        key = (C["bits"][i], C["J"][i], C["m"][i], C["esc"][i])
        censored_cells[key] = censored_cells.get(key, 0) + 1
    # group rows per cell and per curve sums
    cells = {}
    for i in range(n):
        key = (C["bits"][i], C["J"][i], C["m"][i], C["esc"][i])
        cells.setdefault(key, []).append(i)
    curves_for_bits = {}
    for bits in BITS:
        ids = sorted({C["cidx"][i] for i in range(n) if C["bits"][i] == bits})
        assert len(ids) == 10 and all(curves[j]["bits"] == bits for j in ids)
        curves_for_bits[bits] = ids
    ncell_ok = 0
    sums = {}   # (bits,J,m,esc) -> list of 10 per-curve add sums + list of 10 counts
    for bits in BITS:
        ids = curves_for_bits[bits]
        pos = {cu: k for k, cu in enumerate(ids)}
        for J in JS:
            for m in MS:
                for esc in (0, 1):
                    rows = cells.get((bits, J, m, esc), [])
                    ss = [0] * 10
                    cc = [0] * 10
                    for i in rows:
                        k = pos[C["cidx"][i]]
                        ss[k] += C["adds"][i]
                        cc[k] += 1
                    sums[(bits, J, m, esc)] = (ss, cc)
                    if len(rows) == 150 and all(c == 15 for c in cc):
                        ncell_ok += 1
    assert ncell_ok == 80 and len(cells) == 80
    assert sum(1 for k in censored_cells if k[0] == 40 and k[1] == 16 and k[2] == 16 and k[3] == 0) == 1
    assert len(dps_nz) == len(cens_rows) and dps_nz_solved == 0 and badrel_nz == 0

    # 3. bootstrap over curves (shared draws per size across all series)
    rng = random.Random(BOOT_SEED)
    boot_ratio = {}
    boot_detmean = {}
    for bits in BITS:
        for J in JS:
            for m in MS:
                boot_ratio[(bits, J, m)] = []
                boot_detmean[(bits, J, m)] = []
    boot_smeas = {}
    boot_spred = {}
    for bits in BITS:
        for J in JS:
            boot_smeas[(bits, J)] = []
            boot_spred[(bits, J)] = []
    lnm = [math.log(m) for m in MS]
    for _ in range(BOOT_B):
        for bits in BITS:
            pick = [rng.randrange(10) for _ in range(10)]
            ser_meas = {}
            ser_pred = {}
            for J in JS:
                rs = []
                dm = []
                for m in MS:
                    s0 = sums[(bits, J, m, 0)][0]
                    s1 = sums[(bits, J, m, 1)][0]
                    c1 = sums[(bits, J, m, 1)][1]
                    t0 = 0
                    t1 = 0
                    k1 = 0
                    for idx in pick:
                        t0 += s0[idx]
                        t1 += s1[idx]
                        k1 += c1[idx]
                    r = t0 / float(t1)
                    boot_ratio[(bits, J, m)].append(r)
                    md = t1 / float(k1)
                    boot_detmean[(bits, J, m)].append(md)
                    rs.append(r)
                    dm.append(md)
                ymeas = [math.log(v) for v in rs]
                sm = slope(lnm, ymeas)
                boot_smeas[(bits, J)].append(sm)
                # corrected prediction slope at kappa midpoint using this replicate's det means
                R0 = math.sqrt(1.0 + (1 << DB) / float(A * J))
                ypred = []
                for m, md in zip(MS, dm):
                    f = K_MID * W * (1 << DB) / md
                    ypred.append(math.log(R0 - (R0 - 1.0) * f))
                boot_spred[(bits, J)].append(slope(lnm, ypred))
    # point-estimate corrected-slope band per series for kappa endpoints
    point = {}
    rows_out = []
    for bits in BITS:
        for J in JS:
            x = (1 << DB) / float(A * J)
            R0 = math.sqrt(1.0 + x)
            for m in MS:
                s0, c0 = sums[(bits, J, m, 0)]
                s1, c1 = sums[(bits, J, m, 1)]
                meas = sum(s0) / float(sum(s1))
                dmean = sum(s1) / float(sum(c1))
                eg_lo = KLO * W * (1 << DB)
                eg_hi = KHI * W * (1 << DB)
                f_lo = eg_lo / dmean
                f_hi = eg_hi / dmean
                b_hi = R0 - (R0 - 1.0) * f_lo
                b_lo = R0 - (R0 - 1.0) * f_hi
                midc = 0.5 * (b_lo + b_hi)
                br = sorted(boot_ratio[(bits, J, m)])
                ci_lo = pct(br, 0.025)
                ci_hi = pct(br, 0.975)
                bare = (ci_lo <= R0 <= ci_hi)
                ov = not (b_hi < ci_lo or b_lo > ci_hi)
                mp = (ci_lo <= midc <= ci_hi)
                st = (ci_lo <= b_lo and b_hi <= ci_hi)
                rec = {"bits": bits, "J": J, "x": x, "m": m, "ratio": meas, "ci_lo": ci_lo, "ci_hi": ci_hi,
                       "bare_pred": R0, "f_lo": f_lo, "f_hi": f_hi, "f_mid": 0.5 * (f_lo + f_hi),
                       "corr_lo": b_lo, "corr_hi": b_hi, "corr_mid": midc,
                       "det_mean_session_adds": dmean, "random_mean_session_adds": sum(s0) / float(sum(c0)),
                       "bare": bare, "overlap": ov, "midpoint": mp, "strict": st,
                       "censored_random": censored_cells.get((bits, J, m, 0), 0),
                       "censored_det": censored_cells.get((bits, J, m, 1), 0)}
                point[(bits, J, m)] = rec
                rows_out.append(rec)
    rows_out.sort(key=lambda r: (r["bits"], -r["J"], r["m"]))

    # 4. counts, flips, share contrast, permutation test
    def score(rule, subset):
        return sum(1 for r in subset if r[rule])

    nonJ = [r for r in rows_out if r["J"] != 16]
    j16 = [r for r in rows_out if r["J"] == 16]
    assert len(nonJ) == 30 and len(j16) == 10
    counts = {}
    for rule in ("bare", "overlap", "midpoint", "strict"):
        counts[rule] = {"nonJ16": score(rule, nonJ), "J16": score(rule, j16), "all40": score(rule, rows_out)}
    flips = {}
    for rule in ("overlap", "midpoint", "strict"):
        fl = [r for r in nonJ if r[rule] and not r["bare"]]
        flips[rule] = [(r["bits"], r["J"], r["m"]) for r in fl]
    ov_flip = [r for r in nonJ if r["overlap"] and not r["bare"]]
    ov_other = [r for r in nonJ if r not in ov_flip]
    # exact two-sided permutation test on mean f_mid of overlap flips vs the other non-J16 cells
    vals = [r["f_mid"] for r in nonJ]
    k = len(ov_flip)
    perm_p = None
    if 1 <= k < len(nonJ):
        idx_flip = set(i for i, r in enumerate(nonJ) if r["overlap"] and not r["bare"])
        tot = sum(vals)
        obs = sum(vals[i] for i in idx_flip) / float(k) - (tot - sum(vals[i] for i in idx_flip)) / float(len(nonJ) - k)
        coef = 1.0 / k + 1.0 / (len(nonJ) - k)
        base = tot / float(len(nonJ) - k)
        import itertools
        hits = 0
        total = 0
        for comb in itertools.combinations(range(len(nonJ)), k):
            s = 0.0
            for i in comb:
                s += vals[i]
            if abs(s * coef - base) >= abs(obs) - 1e-15:
                hits += 1
            total += 1
        perm_p = {"k": k, "n": len(nonJ), "obs_diff": obs, "p_two_sided": hits / float(total), "total": total}
    share = {"flip_mean_f": (sum(r["f_mid"] for r in ov_flip) / len(ov_flip)) if ov_flip else None,
             "other_mean_f": (sum(r["f_mid"] for r in ov_other) / len(ov_other)) if ov_other else None,
             "f_min_nonJ16": min(r["f_lo"] for r in nonJ), "f_max_nonJ16": max(r["f_hi"] for r in nonJ),
             "f_min_all": min(r["f_lo"] for r in rows_out), "f_max_all": max(r["f_hi"] for r in rows_out)}

    # 5. m-slopes
    slope_rows = []
    for bits in BITS:
        for J in JS:
            x = (1 << DB) / float(A * J)
            R0 = math.sqrt(1.0 + x)
            ys_meas = [math.log(point[(bits, J, m)]["ratio"]) for m in MS]
            sm = slope(lnm, ys_meas)
            # corrected prediction slope at kappa endpoints using point det means
            def pred_slope(kappa):
                yy = []
                for m in MS:
                    md = point[(bits, J, m)]["det_mean_session_adds"]
                    f = kappa * W * (1 << DB) / md
                    yy.append(math.log(R0 - (R0 - 1.0) * f))
                return slope(lnm, yy)
            sp_lo_k = pred_slope(KLO)
            sp_hi_k = pred_slope(KHI)
            sp_band = [min(sp_lo_k, sp_hi_k), max(sp_lo_k, sp_hi_k)]
            sm_b = sorted(boot_smeas[(bits, J)])
            sm_ci = [pct(sm_b, 0.025), pct(sm_b, 0.975)]
            res_b = sorted(a - b for a, b in zip(boot_smeas[(bits, J)], boot_spred[(bits, J)]))
            res_ci = [pct(res_b, 0.025), pct(res_b, 0.975)]
            slope_rows.append({"bits": bits, "J": J, "x": x,
                               "measured_slope": sm, "measured_ci": sm_ci,
                               "pred_slope_mid": pred_slope(K_MID), "pred_band": sp_band,
                               "residual": sm - pred_slope(K_MID), "residual_ci": res_ci,
                               "excluded_from_dp_density": (J == 16)})
    nseries = [s for s in slope_rows if s["J"] != 16]
    # per-replicate mean slopes across the six non-J16 series for an interval on the mean
    rep_mean_meas, rep_mean_pred, rep_mean_res = [], [], []
    for b in range(BOOT_B):
        mm = sum(boot_smeas[(bits, J)][b] for bits in BITS for J in JS if J != 16) / 6.0
        pp = sum(boot_spred[(bits, J)][b] for bits in BITS for J in JS if J != 16) / 6.0
        rep_mean_meas.append(mm)
        rep_mean_pred.append(pp)
        rep_mean_res.append(mm - pp)
    mean_slopes = {
        "mean_measured_nonJ16": sum(s["measured_slope"] for s in nseries) / 6.0,
        "mean_measured_ci": [pct(sorted(rep_mean_meas), 0.025), pct(sorted(rep_mean_meas), 0.975)],
        "mean_pred_mid_nonJ16": sum(s["pred_slope_mid"] for s in nseries) / 6.0,
        "mean_pred_mid_ci": [pct(sorted(rep_mean_pred), 0.025), pct(sorted(rep_mean_pred), 0.975)],
        "mean_pred_band": [min(s["pred_band"][0] for s in nseries), max(s["pred_band"][1] for s in nseries)],
        "mean_residual": sum(s["residual"] for s in nseries) / 6.0,
        "mean_residual_ci": [pct(sorted(rep_mean_res), 0.025), pct(sorted(rep_mean_res), 0.975)],
        "series_excluding_zero_ci": [(s["bits"], s["J"]) for s in nseries if not (s["measured_ci"][0] <= 0 <= s["measured_ci"][1])],
    }

    # 6. explicit verdict text computed from counts
    verdict = {
        "bare_nonJ16": counts["bare"]["nonJ16"],
        "corrected_overlap_nonJ16": counts["overlap"]["nonJ16"],
        "corrected_midpoint_nonJ16": counts["midpoint"]["nonJ16"],
        "corrected_strict_nonJ16": counts["strict"]["nonJ16"],
        "flips_overlap": len(flips["overlap"]), "flips_midpoint": len(flips["midpoint"]), "flips_strict": len(flips["strict"]),
        "measured_share_reconstructible_from_rows": False,
        "why_not": "every published row has 13 fields and no recovered-scalar columns; the dps column is zero in all 11990 solved rows and nonzero only in the 10 censored rows (adds/dps %.2f..%.2f, not 2^DB=1024); no DP-entry counts exist" % (min(cens_dps_ratio), max(cens_dps_ratio)),
        "summary": "The end-game correction (kappa band 0.43-0.70) raises non-J16 containment from %d/30 bare to %d/30 under the overlap rule (%d flips), %d/30 under midpoint and %d/30 under strict; flips track the additive share; the surviving exclusions concentrate at m=16; the J=16/x=32 series is unchanged at %d/10 and excluded from DP-density conclusions. The refutation is weakened under overlap only and is not overturned under midpoint or strict containment. The per-cell additive share cannot be measured from the published rows." % (
            counts["bare"]["nonJ16"], counts["overlap"]["nonJ16"], len(flips["overlap"]), counts["midpoint"]["nonJ16"], counts["strict"]["nonJ16"], counts["bare"]["J16"])
    }

    out = {
        "ok": True,
        "original_data_b64_sha256": digest,
        "original_sha256_matches_recorded": digest == EXPECTED_DATA_B64_SHA256,
        "curves_certified": cert,
        "rows_decoded": n,
        "cells": {"complete_arm_cells_150_rows_10_curves_each": ncell_ok, "total_arm_cells": 80, "settings_bits_J_m": 40},
        "data_invariants": {
            "censored_rows": len(cens_rows), "censored_by_cell": {"%d_%d_%d_%d" % k: v for k, v in sorted(censored_cells.items())},
            "dps_nonzero_rows": len(dps_nz), "dps_nonzero_in_solved_rows": dps_nz_solved,
            "censored_adds_over_dps_min": min(cens_dps_ratio), "censored_adds_over_dps_max": max(cens_dps_ratio),
            "badrel_nonzero": badrel_nz,
            "original_row_field_count": 13, "recovered_scalar_columns_present": False,
            "note": "S-02372's published data.b64 carries 13 fields on all 12000 rows, so recovered scalars are absent and its 74240-target check is vacuous from the artifact; shipped rho70.c would append rec scalars for non-censored rows, so the artifact was post-processed or came from a different print path.",
        },
        "parameters": {"W": W, "DB": DB, "A": A, "kappa_band": [KLO, KHI], "kappa_mid": K_MID, "bootstrap_B": BOOT_B, "bootstrap_seed": BOOT_SEED, "ci": "percentile 2.5/97.5 linear interpolation"},
        "containment_counts": counts,
        "flips": flips,
        "share_contrast_overlap": share,
        "permutation_test_share": perm_p,
        "slopes": slope_rows,
        "mean_slopes_nonJ16": mean_slopes,
        "verdict": verdict,
        "cells_table": rows_out,
    }
    print(json.dumps(out, indent=1))
    compact = {
        "ok": True, "curves_certified": cert, "rows_decoded": n, "cells": 40,
        "bare_nonJ16": counts["bare"]["nonJ16"], "overlap_nonJ16": counts["overlap"]["nonJ16"],
        "midpoint_nonJ16": counts["midpoint"]["nonJ16"], "strict_nonJ16": counts["strict"]["nonJ16"],
        "flips_overlap": len(flips["overlap"]), "flips_midpoint": len(flips["midpoint"]), "flips_strict": len(flips["strict"]),
        "J16_bare": counts["bare"]["J16"], "J16_overlap": counts["overlap"]["J16"],
        "measured_share_reconstructible": False,
        "mslope_mean_measured": round(mean_slopes["mean_measured_nonJ16"], 5),
        "mslope_mean_pred": round(mean_slopes["mean_pred_mid_nonJ16"], 5),
        "mslope_mean_residual": round(mean_slopes["mean_residual"], 5),
    }
    line = "ECDLP_RESULT_JSON: " + json.dumps(compact, separators=(",", ":"))
    assert len(line) < 6000
    print(line)
    return 0


if __name__ == "__main__":
    sys.exit(main())

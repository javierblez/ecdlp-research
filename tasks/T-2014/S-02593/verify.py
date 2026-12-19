#!/usr/bin/env python3
"""T-2014 verifier and analysis (stdlib only, fresh code; no peer code executed).
Reads rows2014.b64 (packed by pack2014.py from the fresh T-2014 Rust engine output):
  - certifies all 20 curves (36-bit prime r, p = 6r - 1 prime, p = 2 mod 3, P on y^2 = x^3 + 1,
    [r]P = O, P != O);
  - checks 900 planted entries and 1800 session rows: 150 paired sessions (300 runs) for each of
    the 6 cells (J in {64,1024}) x (m in {1,4,16}) x arms {0 random-different, 1 index+1},
    identical seeds across arms and curve assignment s % 20;
  - for every non-censored row recomputes Q_q = [planted_q]P and checks [recovered_q]P == Q_q for
    every target q (and recovered == planted); counts verified scalars, censored rows, badrel;
  - per cell recomputes eg = adds - 2^DB * dps, mean eg, deterministic-arm mean D + eg, measured
    share f = mean(eg)/mean(det adds), measured kappa_hat = mean(eg)/(W*2^DB), 95% curve-cluster
    bootstrap CIs over the 20 curves (B = 2000, seed 20261219), the paired random/deterministic
    ratio R_meas = sum(rand adds)/sum(det adds) with CI, and scores:
      bare: CI contains R0 = sqrt(1+x)
      measured-f corrected prediction R0 - (R0-1)f with band from the f CI:
        strict (whole band in CI), overlap (CI intersects band), midpoint (band midpoint in CI)
      imported-kappa band (kappa in [0.43, 0.70]) as secondary.
Prints full JSON and a final compact line prefixed ECDLP_RESULT_JSON: matching reproduce.expected.
"""
import base64, json, math, os, random, struct, sys, zlib

W, DB, A = 64, 10, 2
KLO, KHI = 0.43, 0.70
JS, MS = (64, 1024), (1, 4, 16)
BOOT_B = 2000
BOOT_SEED = 20261219
PAIRS = 150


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
        k >>= 1
        if k:
            Q = eadd(Q, Q, p)
    return R


def pct(v, q):
    pos = q * (len(v) - 1)
    lo = int(math.floor(pos))
    hi = min(len(v) - 1, lo + 1)
    fr = pos - lo
    return v[lo] * (1.0 - fr) + v[hi] * fr


def decode(path):
    raw = zlib.decompress(base64.b64decode(open(path, "rb").read()))
    assert raw[:8] == b"T2014v1\x00"
    off = 8
    nc = raw[off]; off += 1
    curves = []
    for _ in range(nc):
        idx, r, p, px, py = struct.unpack_from("<BQQQQ", raw, off); off += 33
        curves.append({"idx": idx, "r": r, "p": p, "P": (px, py)})
    np_ = struct.unpack_from("<H", raw, off)[0]; off += 2
    planted = {}
    for _ in range(np_):
        J, m, s, seed = struct.unpack_from("<HBBQ", raw, off); off += 12
        ns = list(struct.unpack_from("<16Q", raw, off)); off += 128
        planted[(J, m, s)] = (seed, ns[:m])
    nr = struct.unpack_from("<H", raw, off)[0]; off += 2
    C = {}
    for name in ("cidx", "bits", "m", "esc", "s", "openw", "cens", "ok", "badrel"):
        C[name] = list(raw[off:off + nr]); off += nr
    for name in ("J", "dps", "entries"):
        C[name] = list(struct.unpack_from("<%dH" % nr, raw, off)); off += 2 * nr
    for name in ("adds", "capres", "nesc"):
        C[name] = list(struct.unpack_from("<%dI" % nr, raw, off)); off += 4 * nr
    C["seed"] = list(struct.unpack_from("<%dQ" % nr, raw, off)); off += 8 * nr
    rec = [[0] * nr for _ in range(16)]
    for q in range(16):
        vals = list(struct.unpack_from("<%dQ" % nr, raw, off)); off += 8 * nr
        rec[q] = vals
    assert off == len(raw)
    rows = []
    for i in range(nr):
        m = C["m"][i]
        rows.append({"cidx": C["cidx"][i], "bits": C["bits"][i], "J": C["J"][i], "m": m, "esc": C["esc"][i], "s": C["s"][i],
                     "seed": C["seed"][i], "adds": C["adds"][i], "dps": C["dps"][i], "entries": C["entries"][i],
                     "openw": C["openw"][i], "capres": C["capres"][i], "nesc": C["nesc"][i], "cens": C["cens"][i],
                     "ok": C["ok"][i], "badrel": C["badrel"][i], "rec": [rec[q][i] for q in range(m)]})
    return curves, planted, rows


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "rows2014.b64")
    curves, planted, rows = decode(path)
    assert len(curves) == 20 and [c["idx"] for c in curves] == list(range(20)) and len(planted) == 900 and len(rows) == 1800
    # 1. certify curves
    cert = 0
    for cv in curves:
        r, p, P = cv["r"], cv["p"], cv["P"]
        ok = (r.bit_length() == 36 and is_prime(r) and p == 6 * r - 1 and is_prime(p) and p % 3 == 2 and
              (P[1] * P[1] - (P[0] ** 3 + 1)) % p == 0 and emul(r, P, p) is None and emul(1, P, p) == P)
        cert += 1 if ok else 0
    assert cert == 20
    # 2. row/planted checks and scalar verification
    by_cell = {}
    for row in rows:
        by_cell.setdefault((row["J"], row["m"], row["esc"]), []).append(row)
    for J in JS:
        for m in MS:
            for esc in (0, 1):
                rs = by_cell.get((J, m, esc), [])
                assert len(rs) == PAIRS and sorted(r["s"] for r in rs) == list(range(PAIRS))
    scalars_verified = 0
    censored = 0
    badrel = 0
    okflags = 0
    qcache = {}
    for row in rows:
        J, m, s, esc, cidx = row["J"], row["m"], row["s"], row["esc"], row["cidx"]
        assert cidx == s % 20 and row["bits"] == 36 and row["badrel"] == 0
        ps, ns = planted[(J, m, s)]
        assert row["seed"] == ps and len(ns) == m and all(1 <= v < curves[cidx]["r"] for v in ns)
        badrel += row["badrel"]
        if row["cens"] == 1:
            censored += 1
            continue
        if row["ok"] != 1:
            okflags += 1
        cv = curves[cidx]; p = cv["p"]; P = cv["P"]; r = cv["r"]
        key = (cidx, J, m, s)
        if key not in qcache:
            qcache[key] = [emul(v, P, p) for v in ns]
        Qs = qcache[key]
        for q in range(m):
            k = row["rec"][q]
            assert 1 <= k < r
            if emul(k, P, p) == Qs[q]:
                scalars_verified += 1
            else:
                okflags += 1
    total_scalars = sum(row["m"] for row in rows if row["cens"] == 0)
    assert scalars_verified == total_scalars and okflags == 0 and censored == 0 and badrel == 0

    # 3. per-cell statistics with curve-cluster bootstrap
    cells = {}
    for J in JS:
        for m in MS:
            det = {r["s"]: r for r in by_cell[(J, m, 1)]}
            rnd = {r["s"]: r for r in by_cell[(J, m, 0)]}
            pairs = []
            for s in range(PAIRS):
                d = det[s]; rr = rnd[s]
                eg = d["adds"] - (1 << DB) * d["dps"]
                pairs.append({"s": s, "curve": s % 20, "a0": rr["adds"], "a1": d["adds"], "eg": eg, "dps1": d["dps"],
                              "dps0": rr["dps"], "entries1": d["entries"], "entries0": rr["entries"],
                              "openw1": d["openw"], "openw0": rr["openw"], "capres1": d["capres"], "capres0": rr["capres"],
                              "nesc1": d["nesc"], "nesc0": rr["nesc"]})
            cells[(J, m)] = pairs
    rng = random.Random(BOOT_SEED)
    reps = {}
    for (J, m) in cells:
        reps[(J, m)] = {"R": [], "f": [], "kappa": []}
    for _ in range(BOOT_B):
        pick_curves = [rng.randrange(20) for _ in range(20)]
        for (J, m), pairs in cells.items():
            bycurve = {}
            for pr in pairs:
                bycurve.setdefault(pr["curve"], []).append(pr)
            sa0 = sa1 = seg = cnt = 0
            for cu in pick_curves:
                for pr in bycurve[cu]:
                    sa0 += pr["a0"]; sa1 += pr["a1"]; seg += pr["eg"]; cnt += 1
            reps[(J, m)]["R"].append(sa0 / float(sa1))
            reps[(J, m)]["f"].append((seg / float(cnt)) / (sa1 / float(cnt)))
            reps[(J, m)]["kappa"].append((seg / float(cnt)) / float(W * (1 << DB)))
    cell_out = []
    for J in JS:
        x = (1 << DB) / float(A * J)
        R0 = math.sqrt(1.0 + x)
        for m in MS:
            pairs = cells[(J, m)]
            n = len(pairs)
            sa0 = sum(p["a0"] for p in pairs); sa1 = sum(p["a1"] for p in pairs); seg = sum(p["eg"] for p in pairs)
            R = sa0 / float(sa1)
            mean_det = sa1 / float(n); mean_eg = seg / float(n); mean_rand = sa0 / float(n)
            f = mean_eg / mean_det
            kappa = mean_eg / float(W * (1 << DB))
            D = mean_det - mean_eg
            bR = sorted(reps[(J, m)]["R"]); bf = sorted(reps[(J, m)]["f"]); bk = sorted(reps[(J, m)]["kappa"])
            R_lo, R_hi = pct(bR, 0.025), pct(bR, 0.975)
            f_lo, f_hi = pct(bf, 0.025), pct(bf, 0.975)
            k_lo, k_hi = pct(bk, 0.025), pct(bk, 0.975)
            # measured-f corrected band: R_corr(f) = R0 - (R0-1) f, decreasing in f
            band_lo = R0 - (R0 - 1.0) * f_hi
            band_hi = R0 - (R0 - 1.0) * f_lo
            mid = 0.5 * (band_lo + band_hi)
            bare = R_lo <= R0 <= R_hi
            strict = (R_lo <= band_lo and band_hi <= R_hi)
            overlap = not (band_hi < R_lo or band_lo > R_hi)
            midpoint = R_lo <= mid <= R_hi
            # secondary: imported kappa band [0.43, 0.70]
            fk_lo = KLO * W * (1 << DB) / mean_det; fk_hi = KHI * W * (1 << DB) / mean_det
            kb_lo = R0 - (R0 - 1.0) * fk_hi; kb_hi = R0 - (R0 - 1.0) * fk_lo
            k_strict = (R_lo <= kb_lo and kb_hi <= R_hi)
            k_overlap = not (kb_hi < R_lo or kb_lo > R_hi)
            k_midpoint = R_lo <= 0.5 * (kb_lo + kb_hi) <= R_hi
            cell_out.append({
                "J": J, "m": m, "x": x, "pairs": n, "R_meas": R, "R_ci": [R_lo, R_hi], "R0": R0,
                "mean_rand_adds": mean_rand, "mean_det_adds": mean_det, "mean_eg": mean_eg, "D": D,
                "f_meas": f, "f_ci": [f_lo, f_hi], "kappa_hat": kappa, "kappa_ci": [k_lo, k_hi],
                "corrected_point": R0 - (R0 - 1.0) * f, "corrected_band": [band_lo, band_hi],
                "contained": {"bare": bare, "strict": strict, "overlap": overlap, "midpoint": midpoint},
                "flip": {"strict": strict and not bare, "overlap": overlap and not bare, "midpoint": midpoint and not bare},
                "imported_kappa_band": [kb_lo, kb_hi],
                "imported_kappa_contained": {"strict": k_strict, "overlap": k_overlap, "midpoint": k_midpoint},
                "imported_kappa_flip_overlap": k_overlap and not bare,
                "f_in_kappa_range": (KLO <= f <= KHI), "f_ci_overlaps_kappa_range": not (f_hi < KLO or f_lo > KHI),
                "kappa_ci_overlaps_kappa_range": not (k_hi < KLO or k_lo > KHI),
                "kappa_in_kappa_range": (KLO <= kappa <= KHI),
                "caps": {"caprestarts_det": sum(p["capres1"] for p in pairs), "caprestarts_rand": sum(p["capres0"] for p in pairs),
                         "escapes_det": sum(p["nesc1"] for p in pairs), "escapes_rand": sum(p["nesc0"] for p in pairs),
                         "entries_det": sum(p["entries1"] for p in pairs), "entries_rand": sum(p["entries0"] for p in pairs),
                         "dps_det": sum(p["dps1"] for p in pairs), "dps_rand": sum(p["dps0"] for p in pairs),
                         "mean_openw_det": sum(p["openw1"] for p in pairs) / float(n),
                         "mean_openw_rand": sum(p["openw0"] for p in pairs) / float(n)},
            })
    def ncnt(key):
        return sum(1 for c in cell_out if c["contained"][key])
    flips = {k: [(c["J"], c["m"]) for c in cell_out if c["flip"][k]] for k in ("strict", "overlap", "midpoint")}
    summary = {
        "bare_contained": ncnt("bare"), "strict_contained": ncnt("strict"), "overlap_contained": ncnt("overlap"),
        "midpoint_contained": ncnt("midpoint"), "cells": 6,
        "caps": sum(c["caps"]["caprestarts_det"] + c["caps"]["caprestarts_rand"] for c in cell_out),
        "escapes": sum(c["caps"]["escapes_det"] + c["caps"]["escapes_rand"] for c in cell_out),
        "f_cells_in_kappa_band": sum(1 for c in cell_out if c["f_in_kappa_range"]),
        "f_cells_ci_overlap_kappa_band": sum(1 for c in cell_out if c["f_ci_overlaps_kappa_range"]),
        "kappa_cells_in_kappa_band": sum(1 for c in cell_out if c["kappa_in_kappa_range"]),
        "kappa_cells_ci_overlap_kappa_band": sum(1 for c in cell_out if c["kappa_ci_overlaps_kappa_range"]),
        "imported_kappa_strict_contained": sum(1 for c in cell_out if c["imported_kappa_contained"]["strict"]),
        "imported_kappa_overlap_contained": sum(1 for c in cell_out if c["imported_kappa_contained"]["overlap"]),
        "imported_kappa_flips_overlap": sum(1 for c in cell_out if c["imported_kappa_flip_overlap"]),
    }
    out = {"ok": True, "curves_certified": cert, "planted_entries": len(planted), "rows": len(rows),
           "scalars_verified": scalars_verified, "censored_rows": censored, "badrel": badrel,
           "bootstrap": {"B": BOOT_B, "seed": BOOT_SEED},
           "summary": summary, "flips": flips,
           "hypothesis": {
               "f_in_0.43_0.70": "measured share f = mean(eg)/mean(det adds) is %.4f..%.4f across cells and never lies in [0.43,0.70]; the S-02413 coefficient with that range is kappa = eg/(W*2^DB), measured here as kappa_hat" % (min(c["f_meas"] for c in cell_out), max(c["f_meas"] for c in cell_out)),
               "kappa_hat_range": [min(c["kappa_hat"] for c in cell_out), max(c["kappa_hat"] for c in cell_out)],
               "kappa_ci_overlap_band_cells": summary["kappa_cells_ci_overlap_kappa_band"],
               "strict_flips": len(flips["strict"]),
           },
           "cells": cell_out}
    print(json.dumps(out, indent=1))
    compact = {"ok": True, "curves_certified": cert, "rows": len(rows), "scalars_verified": scalars_verified,
               "censored": censored, "badrel": badrel, "cells": 6,
               "bare_contained": summary["bare_contained"], "strict_contained": summary["strict_contained"],
               "overlap_contained": summary["overlap_contained"], "midpoint_contained": summary["midpoint_contained"],
               "flips_strict": len(flips["strict"]), "flips_overlap": len(flips["overlap"]),
               "f_cells_ci_overlap_kappa_band": summary["f_cells_ci_overlap_kappa_band"],
               "kappa_cells_ci_overlap_kappa_band": summary["kappa_cells_ci_overlap_kappa_band"],
               "cap_restarts": summary["caps"], "imported_kappa_strict_contained": summary["imported_kappa_strict_contained"]}
    line = "ECDLP_RESULT_JSON: " + json.dumps(compact, separators=(",", ":"))
    assert len(line) < 6000
    print(line)
    return 0


if __name__ == "__main__":
    sys.exit(main())

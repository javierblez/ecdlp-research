#!/usr/bin/env python3
"""T-2028 verifier and analysis (stdlib only, fresh; no peer code executed).
Reads rows2028.b64 packed by pack2028.py from the T-2028 Rust engine output. Blob layout:
  magic b'T2028v1\\0' (same columnar layout as T-2014 plus one u32 column resid = T_unf)
  u8 ncurves; per curve '<BQQQQ' idx, r, p, Px, Py
  u16 nplant; per planted '<HBBQ' J, m, s, seed + 16 xu64 scalars
  u16 nrows; cols: 9 byte (cidx,bits,m,esc,s,openw,cens,ok,badrel), 3 u16 (J,dps,entries),
  4 u32 (adds,capres,nesc,resid), u64 seed, 16 x nrows u64 rec.
Checks: certifies 20 curves; checks 900 planted entries and 1800 rows (150 pairs per cell, arms
paired, seeds shared, curve = s mod 20); re-checks every recovered scalar [rec_q]P = Q_q with
Q_q = [planted_q]P. Per cell computes T_unf = mean unfinished-trail sum at relation close over
the 150 deterministic-arm sessions, kappa_T = T_unf/(W*2^DB) and f_T = T_unf/mean(det additions)
with curve-cluster bootstrap CIs (B=2000, seed 20261219), the paired ratio R = sum(rand adds)/
sum(det adds) with CI, the corrected prediction R0 - (R0-1)*f_T with band from the f_T CI, and
strict/midpoint/overlap containment and flips; also reports the S-02593 eg = adds-2^DB*dps share
for direct comparison. Prints full JSON and the compact ECDLP_RESULT_JSON line.
"""
import base64, json, math, os, random, struct, sys, zlib

W, DB, A = 64, 10, 2
KLO, KHI = 0.43, 0.70
JS, MS = (64, 1024), (1, 4, 16)
BOOT_B, BOOT_SEED, PAIRS = 2000, 20261219, 150


def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        a %= n
        if a == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True

def eadd(P, Q, p):
    if P is None: return Q
    if Q is None: return P
    (x1, y1), (x2, y2) = P, Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        m = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    return (x3, (m * (x1 - x3) - y1) % p)

def emul(k, P, p):
    R, Q = None, P
    while k:
        if k & 1: R = eadd(R, Q, p)
        k >>= 1
        if k: Q = eadd(Q, Q, p)
    return R

def pct(v, q):
    pos = q * (len(v) - 1); lo = int(math.floor(pos)); hi = min(len(v) - 1, lo + 1); fr = pos - lo
    return v[lo] * (1 - fr) + v[hi] * fr

def decode(path):
    raw = zlib.decompress(base64.b64decode(open(path, "rb").read()))
    assert raw[:8] == b"T2028v1\x00"
    off = 8; nc = raw[off]; off += 1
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
    for name in ("adds", "capres", "nesc", "resid"):
        C[name] = list(struct.unpack_from("<%dI" % nr, raw, off)); off += 4 * nr
    C["seed"] = list(struct.unpack_from("<%dQ" % nr, raw, off)); off += 8 * nr
    rec = []
    for q in range(16):
        rec.append(list(struct.unpack_from("<%dQ" % nr, raw, off))); off += 8 * nr
    assert off == len(raw)
    rows = []
    for i in range(nr):
        m = C["m"][i]
        rows.append({"cidx": C["cidx"][i], "bits": C["bits"][i], "J": C["J"][i], "m": m, "esc": C["esc"][i], "s": C["s"][i],
                     "seed": C["seed"][i], "adds": C["adds"][i], "dps": C["dps"][i], "entries": C["entries"][i],
                     "openw": C["openw"][i], "resid": C["resid"][i], "capres": C["capres"][i], "nesc": C["nesc"][i],
                     "cens": C["cens"][i], "ok": C["ok"][i], "badrel": C["badrel"][i], "rec": [rec[q][i] for q in range(m)]})
    return curves, planted, rows

def main():
    here = os.path.dirname(os.path.abspath(__file__))
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(here, "rows2028.b64")
    curves, planted, rows = decode(path)
    assert len(curves) == 20 and [c["idx"] for c in curves] == list(range(20)) and len(planted) == 900 and len(rows) == 1800
    cert = 0
    for cv in curves:
        r, p, P = cv["r"], cv["p"], cv["P"]
        ok = (r.bit_length() == 36 and is_prime(r) and p == 6 * r - 1 and is_prime(p) and p % 3 == 2 and
              (P[1] * P[1] - (P[0] ** 3 + 1)) % p == 0 and emul(r, P, p) is None and emul(1, P, p) == P)
        cert += 1 if ok else 0
    assert cert == 20
    by_cell = {}
    for row in rows:
        by_cell.setdefault((row["J"], row["m"], row["esc"]), []).append(row)
    for J in JS:
        for m in MS:
            for esc in (0, 1):
                rs = by_cell.get((J, m, esc), [])
                assert len(rs) == PAIRS and sorted(r["s"] for r in rs) == list(range(PAIRS))
    scalars_verified = censored = badrel = okflags = 0
    qcache = {}
    for row in rows:
        J, m, s, cidx = row["J"], row["m"], row["s"], row["cidx"]
        assert cidx == s % 20 and row["bits"] == 36 and row["badrel"] == 0
        ps, ns = planted[(J, m, s)]
        assert row["seed"] == ps and len(ns) == m and all(1 <= v < curves[cidx]["r"] for v in ns)
        badrel += row["badrel"]
        if row["cens"] == 1: censored += 1; continue
        if row["ok"] != 1: okflags += 1
        cv = curves[cidx]; p = cv["p"]; P = cv["P"]; r = cv["r"]
        key = (cidx, J, m, s)
        if key not in qcache: qcache[key] = [emul(v, P, p) for v in ns]
        for q in range(m):
            k = row["rec"][q]
            assert 1 <= k < r
            if emul(k, P, p) == qcache[key][q]: scalars_verified += 1
            else: okflags += 1
    assert scalars_verified == sum(row["m"] for row in rows if row["cens"] == 0) and okflags == 0 and censored == 0 and badrel == 0
    cells = {}
    for J in JS:
        for m in MS:
            det = {r["s"]: r for r in by_cell[(J, m, 1)]}; rnd = {r["s"]: r for r in by_cell[(J, m, 0)]}
            pairs = []
            for s in range(PAIRS):
                d = det[s]; rr = rnd[s]
                pairs.append({"s": s, "curve": s % 20, "a0": rr["adds"], "a1": d["adds"], "runf": d["resid"],
                              "eg": d["adds"] - (1 << DB) * d["dps"], "dps1": d["dps"], "entries1": d["entries"],
                              "openw1": d["openw"], "capres1": d["capres"], "capres0": rr["capres"], "nesc1": d["nesc"], "nesc0": rr["nesc"]})
            cells[(J, m)] = pairs
    rng = random.Random(BOOT_SEED)
    reps = {k: {"R": [], "fT": [], "kT": [], "fE": []} for k in cells}
    for _ in range(BOOT_B):
        pick = [rng.randrange(20) for _ in range(20)]
        for (J, m), pairs in cells.items():
            byc = {}
            for pr in pairs: byc.setdefault(pr["curve"], []).append(pr)
            sa0 = sa1 = sT = sE = cnt = 0
            for cu in pick:
                for pr in byc[cu]:
                    sa0 += pr["a0"]; sa1 += pr["a1"]; sT += pr["runf"]; sE += pr["eg"]; cnt += 1
            md = sa1 / float(cnt)
            reps[(J, m)]["R"].append(sa0 / float(sa1))
            reps[(J, m)]["fT"].append((sT / float(cnt)) / md)
            reps[(J, m)]["kT"].append((sT / float(cnt)) / float(W * (1 << DB)))
            reps[(J, m)]["fE"].append((sE / float(cnt)) / md)
    cell_out = []
    for J in JS:
        x = (1 << DB) / float(A * J); R0 = math.sqrt(1.0 + x)
        for m in MS:
            pairs = cells[(J, m)]; n = len(pairs)
            sa0 = sum(p["a0"] for p in pairs); sa1 = sum(p["a1"] for p in pairs)
            sT = sum(p["runf"] for p in pairs); sE = sum(p["eg"] for p in pairs)
            R = sa0 / float(sa1); mean_det = sa1 / float(n); mean_T = sT / float(n); mean_eg = sE / float(n)
            fT = mean_T / mean_det; fE = mean_eg / mean_det
            kT = mean_T / float(W * (1 << DB)); kE = mean_eg / float(W * (1 << DB))
            D_T = mean_det - mean_T
            def ci(key):
                v = sorted(reps[(J, m)][key]); return [pct(v, 0.025), pct(v, 0.975)]
            Rci = ci("R"); fTci = ci("fT"); kTci = ci("kT")
            band = [R0 - (R0 - 1.0) * fTci[1], R0 - (R0 - 1.0) * fTci[0]]
            mid = 0.5 * (band[0] + band[1])
            bare = Rci[0] <= R0 <= Rci[1]
            strict = (Rci[0] <= band[0] and band[1] <= Rci[1])
            overlap = not (band[1] < Rci[0] or band[0] > Rci[1])
            midpoint = Rci[0] <= mid <= Rci[1]
            fk_lo = KLO * W * (1 << DB) / mean_det; fk_hi = KHI * W * (1 << DB) / mean_det
            kb_lo = R0 - (R0 - 1.0) * fk_hi; kb_hi = R0 - (R0 - 1.0) * fk_lo
            # per-pair unfinished-trail distribution summary
            rv = sorted(p["runf"] for p in pairs)
            cell_out.append({
                "J": J, "m": m, "x": x, "pairs": n, "R_meas": R, "R_ci": Rci, "R0": R0,
                "mean_rand_adds": sa0 / float(n), "mean_det_adds": mean_det, "mean_T_unf": mean_T,
                "T_unf_median": rv[n // 2], "T_unf_min": rv[0], "T_unf_max": rv[-1], "D_measured": D_T,
                "f_T": fT, "f_T_ci": fTci, "kappa_T": kT, "kappa_T_ci": kTci,
                "kappa_eg": kE, "f_eg": fE, "kappa_T_in_band": (KLO <= kT <= KHI),
                "kappa_T_ci_overlaps_band": not (kTci[1] < KLO or kTci[0] > KHI),
                "corrected_point": R0 - (R0 - 1.0) * fT, "corrected_band": band,
                "contained": {"bare": bare, "strict": strict, "overlap": overlap, "midpoint": midpoint},
                "flip": {"strict": strict and not bare, "overlap": overlap and not bare, "midpoint": midpoint and not bare},
                "imported_kappa_band": [kb_lo, kb_hi],
                "imported_kappa_flip_overlap": (not (kb_hi < Rci[0] or kb_lo > Rci[1])) and not bare,
                "mean_openw_det": sum(p["openw1"] for p in pairs) / float(n),
                "caprestarts_total": sum(p["capres1"] + p["capres0"] for p in pairs),
                "escapes_total": sum(p["nesc1"] + p["nesc0"] for p in pairs),
            })
    def ncnt(k): return sum(1 for c in cell_out if c["contained"][k])
    flips = {k: [(c["J"], c["m"]) for c in cell_out if c["flip"][k]] for k in ("strict", "overlap", "midpoint")}
    s = {"bare_contained": ncnt("bare"), "strict_contained": ncnt("strict"), "overlap_contained": ncnt("overlap"),
         "midpoint_contained": ncnt("midpoint"), "cells": 6,
         "kappa_T_in_band": sum(1 for c in cell_out if c["kappa_T_in_band"]),
         "kappa_T_ci_overlaps_band": sum(1 for c in cell_out if c["kappa_T_ci_overlaps_band"]),
         "imported_kappa_flips_overlap": sum(1 for c in cell_out if c["imported_kappa_flip_overlap"]),
         "cap_restarts_total": sum(c["caprestarts_total"] for c in cell_out),
         "escapes_total": sum(c["escapes_total"] for c in cell_out)}
    out = {"ok": True, "curves_certified": cert, "planted_entries": len(planted), "rows": len(rows),
           "scalars_verified": scalars_verified, "censored_rows": censored, "badrel": badrel,
           "bootstrap": {"B": BOOT_B, "seed": BOOT_SEED}, "summary": s, "flips": flips,
           "ranges": {"kappa_T": [min(c["kappa_T"] for c in cell_out), max(c["kappa_T"] for c in cell_out)],
                      "kappa_T_ci_low_min": min(c["kappa_T_ci"][0] for c in cell_out),
                      "kappa_T_ci_high_max": max(c["kappa_T_ci"][1] for c in cell_out),
                      "f_T": [min(c["f_T"] for c in cell_out), max(c["f_T"] for c in cell_out)]},
           "cells": cell_out}
    print(json.dumps(out, indent=1))
    compact = {"ok": True, "curves_certified": cert, "rows": len(rows), "scalars_verified": scalars_verified,
               "censored": censored, "cells": 6, "bare_contained": s["bare_contained"], "strict_contained": s["strict_contained"],
               "overlap_contained": s["overlap_contained"], "midpoint_contained": s["midpoint_contained"],
               "flips_strict": len(flips["strict"]), "flips_overlap": len(flips["overlap"]), "flips_midpoint": len(flips["midpoint"]),
               "kappa_T_cells_in_band": s["kappa_T_in_band"], "kappa_T_cells_ci_overlap_band": s["kappa_T_ci_overlaps_band"],
               "kappa_T_min": round(min(c["kappa_T"] for c in cell_out), 5), "kappa_T_max": round(max(c["kappa_T"] for c in cell_out), 5)}
    line = "ECDLP_RESULT_JSON: " + json.dumps(compact, separators=(",", ":"))
    assert len(line) < 6000
    print(line)
    return 0

if __name__ == "__main__":
    sys.exit(main())

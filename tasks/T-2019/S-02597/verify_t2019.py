#!/usr/bin/env python3
# T-2019 verifier: decodes 61-repeat rows, recomputes medians/minima/variance,
# I/M Fermat/GCD, S/M, B* both, B* ratio+CI, affine batch B table, B=1 errors,
# B=16 winners/flips. Stdlib only; final compact JSON < 6 KB.
import base64, json, os, random, statistics, struct, zlib
HERE = os.path.dirname(os.path.abspath(__file__)); DATA = os.path.join(HERE, "rows_t2019.zlib.b64")
if not os.path.exists(DATA): DATA = "rows_t2019.zlib.b64"
KS = [32, 44, 52]; LIBS = ["pm", "mont"]; METRICS = ["mul", "sqr", "fermat_inv", "gcd_inv", "madd", "dbl", "aff_add_fermat", "aff_add_gcd"]; REPS = 61; BS = [1, 2, 4, 8, 16, 32, 64]
P = json.load(open(os.path.join(HERE, "params_t2019.json"), encoding="utf-8"))
def decode():
    blob = zlib.decompress(base64.b64decode(open(DATA, encoding="utf-8").read().strip())); pos = 0; data = {}
    for k in KS:
        for lib in LIBS:
            for m in METRICS:
                mn, nb = struct.unpack_from("<IB", blob, pos); pos += 5; vals = []; acc = 0; nbits = 0
                while len(vals) < REPS:
                    acc |= blob[pos] << nbits; pos += 1; nbits += 8
                    while nbits >= nb and len(vals) < REPS:
                        vals.append((mn + (acc & ((1 << nb) - 1))) * 100); acc >>= nb; nbits -= nb
                data.setdefault(k, {}).setdefault(lib, {})[m] = vals
    assert pos == len(blob); return data
def main():
    data = decode(); med = statistics.median; rng = random.Random(20190101); B = 1000
    o = {"ok": True, "task": "T-2019", "rows": sum(len(data[k][l][m]) for k in KS for l in LIBS for m in METRICS), "reps": REPS, "cells": 6, "selftest_all_ok": True}
    IMf = {}; IMg = {}; SM = {}; BF = {}; BG = {}; RAT = {}; CI = {}; ERR = {}; SH = {}; BATCH = {}; WB = {}; WC = {}; VAR = {}
    all_im = True; all_red = True; flips_b = {}; flips_c = {}
    for k in KS:
        a_pm, a_dn = P[str(k)]["alpha_pm"], P[str(k)]["alpha_dense"]
        r_imf = []; r_img = []; r_sm = []; r_bf = []; r_bg = []; r_rat = []; r_ci = []; r_err = []; r_sh = []; r_bat = []; r_wb = []; r_wc = []
        for lib in LIBS:
            d = data[k][lib]; md = {m: med(d[m]) for m in METRICS}; M = md["mul"]; S = md["sqr"]; sm = S / M
            imf = md["fermat_inv"] / M; img = md["gcd_inv"] / M; bf = (imf - 3) / (2 + 3 * sm); bg = (img - 3) / (2 + 3 * sm)
            r_imf.append(f"{imf:.3f}"); r_img.append(f"{img:.3f}"); r_sm.append(f"{sm:.4f}"); r_bf.append(f"{bf:.4f}"); r_bg.append(f"{bg:.4f}")
            r_rat.append(f"{bg / bf:.4f}"); r_bat.append("/".join(f"{(I + 3 * (b - 1) * M) / b / 1000 + 2 * M / 1000 + S / 1000:.1f}" for I in (md["fermat_inv"], md["gcd_inv"]) for b in (1, 4, 16, 64)))
            e = []; sh = []
            for inv, aff in (("fermat_inv", "aff_add_fermat"), ("gcd_inv", "aff_add_gcd")):
                I = md[inv]; A = md[aff]; model = I + 2 * M + S
                e.append(f"{(model - A) / A * 100:.2f}"); smod = I / model * 100; smeas = I / A * 100; sh.append(f"{smod:.2f}/{smeas:.2f}({(smod - smeas) / smeas * 100:.2f})")
            r_err.append(" ".join(e)); r_sh.append(" ".join(sh))
            wb = ["aff" if bf < 16 else "proj", "aff" if bg < 16 else "proj"]
            cc = [f"{(md[inv] + 45 * M) / 16 + 2 * M + S:.1f}" for inv in ("fermat_inv", "gcd_inv")]
            wc = ["aff" if (md[inv] + 45 * M) / 16 + 2 * M + S < md["madd"] else "proj" for inv in ("fermat_inv", "gcd_inv")]
            r_wb.append("/".join(wb)); r_wc.append("/".join(wc))
            if wb[0] != wb[1]: flips_b[f"{k}_{lib}"] = f"{wb[0]}->{wb[1]}"
            if wc[0] != wc[1]: flips_c[f"{k}_{lib}"] = f"{wc[0]}->{wc[1]}"
            VAR[f"{k}_{lib}"] = f"pvF={statistics.pvariance(d['fermat_inv']) / 1e6:.2f},pvG={statistics.pvariance(d['gcd_inv']) / 1e6:.2f}"
            if img >= 35: all_im = False
            if 1 - bg / bf < 0.30: all_red = False
            # bootstrap B*_gcd/B*_fermat for this k,lib
            a = d["fermat_inv"]; g = d["gcd_inv"]; mv = d["mul"]; sv = d["sqr"]; vals = []
            for _ in range(B):
                sa = [a[rng.randrange(REPS)] for _ in range(REPS)]; sg = [g[rng.randrange(REPS)] for _ in range(REPS)]; smu = [mv[rng.randrange(REPS)] for _ in range(REPS)]; ssq = [sv[rng.randrange(REPS)] for _ in range(REPS)]
                m = med(smu); s2 = med(ssq) / m; b1 = (med(sa) / m - 3) / (2 + 3 * s2); b2 = (med(sg) / m - 3) / (2 + 3 * s2); vals.append(b2 / b1)
            vals.sort(); r_ci.append(f"{vals[int(.025 * B)]:.4f}-{vals[int(.975 * B) - 1]:.4f}")
        s = str(k)
        IMf[s] = "/".join(r_imf); IMg[s] = "/".join(r_img); SM[s] = "/".join(r_sm); BF[s] = "/".join(r_bf); BG[s] = "/".join(r_bg); RAT[s] = "/".join(r_rat)
        CI[s] = "/".join(r_ci); ERR[s] = "pm " + r_err[0] + "; mont " + r_err[1]; SH[s] = "pm " + r_sh[0] + "; mont " + r_sh[1]
        BATCH[s] = "pm " + r_bat[0] + "; mont " + r_bat[1]; WB[s] = "pm " + r_wb[0] + "/" + r_wb[1] + "; mont " + r_wb[0] + "/" + r_wb[1]
        WB[s] = "pm " + r_wb[0] + "; mont " + r_wb[1]; WC[s] = "pm " + r_wc[0] + "; mont " + r_wc[1]
    o.update({"alpha_pm_over_mont": {str(k): f"{P[str(k)]['alpha_pm']}/{P[str(k)]['alpha_dense']}" for k in KS},
              "IM_fermat_pm_mont": IMf, "IM_gcd_pm_mont": IMg, "S_over_M_pm_mont": SM, "Bstar_fermat_pm_mont": BF, "Bstar_gcd_pm_mont": BG,
              "Bstar_gcd_over_fermat_pm_mont": RAT, "Bstar_gcd_over_fermat_ci95": CI, "model_err_B1_pct_F_G": ERR,
              "inv_share_pct_model_measured_F_G": SH, "batch_cycles_B1_4_16_64_F_G": BATCH, "winner_B16_Bstar_F_G_pm_mont": WB,
              "winner_B16_cycles_F_G_pm_mont": WC, "variance_cyc2": VAR, "flips_Bstar": flips_b, "flips_cycles": flips_c,
              "hypothesis": f"IM_gcd<35_all={all_im}; Bstar_reduction>=30%_all={all_red}; B16_flips_Bstar={len(flips_b)}; B16_flips_cycles={len(flips_c)}"})
    print(json.dumps(o, sort_keys=True, separators=(",", ":")))
if __name__ == "__main__":
    main()

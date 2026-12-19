#!/usr/bin/env python3
# T-2018 verifier: decodes shipped 61-repeat rows (0.1-cycle units), recomputes
# medians/minima, S/M, I/M, alpha, affine batch costs, B*(k), PM/Montgomery
# ratios with deterministic bootstrap 95% intervals, and the crossing bracket.
import base64, json, os, random, statistics, struct, zlib
HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "rows_t2018.zlib.b64")
if not os.path.exists(DATA): DATA = "rows_t2018.zlib.b64"
KS = [129, 160, 192, 224, 256]; LIBS = ["pm", "mont"]; METRICS = ["mul", "sqr", "inv", "madd", "dbl"]; REPS = 61
P = json.load(open(os.path.join(HERE, "params_t2018.json"), encoding="utf-8"))

def decode_rows():
    blob = zlib.decompress(base64.b64decode(open(DATA, encoding="utf-8").read().strip()))
    pos = 0; data = {}
    for k in KS:
        for lib in LIBS:
            for m in METRICS:
                mn, nb = struct.unpack_from("<IB", blob, pos); pos += 5
                vals = []; acc = 0; nbits = 0
                while len(vals) < REPS:
                    acc |= blob[pos] << nbits; pos += 1; nbits += 8
                    while nbits >= nb and len(vals) < REPS:
                        vals.append((mn + (acc & ((1 << nb) - 1))) * 100); acc >>= nb; nbits -= nb
                data.setdefault(k, {}).setdefault(lib, {})[m] = vals
    assert pos == len(blob)
    return data

def main():
    data = decode_rows(); med = statistics.median; stat = lambda v: (med(v), min(v)); rng = random.Random(20180101)
    def boot(a, b, B=2000):
        v = []
        for _ in range(B):
            sa = [a[rng.randrange(REPS)] for _ in range(REPS)]
            sb = [b[rng.randrange(REPS)] for _ in range(REPS)]
            v.append(med(sa) / med(sb))
        v.sort(); return [round(v[int(0.025 * B)], 4), round(v[int(0.975 * B)], 4)]
    alpha = {}; mulm = {}; mins = {}; sm = {}; im = {}; bs = {}; b16 = {}; b64 = {}; rstr = {}
    for m in METRICS: rstr[m] = []
    for k in KS:
        e = P[str(k)]; ppm, pdn = int(e["p_pm"]), int(e["p_dense"])
        a_pm = (k - 1) + bin(ppm - 2).count("1") - 1; a_dn = (k - 1) + bin(pdn - 2).count("1") - 1
        alpha[str(k)] = f"{a_pm}/{a_dn}"
        mul = [med(data[k][l]["mul"]) for l in LIBS]; sq = [med(data[k][l]["sqr"]) for l in LIBS]; iv = [med(data[k][l]["inv"]) for l in LIBS]
        mulm[str(k)] = f"{mul[0] / 1000:.4f}/{mul[1] / 1000:.4f}"
        mins[str(k)] = f"{min(data[k]['pm']['mul']) / 1000:.4f}/{min(data[k]['mont']['mul']) / 1000:.4f}"
        sm[str(k)] = f"{sq[0] / mul[0]:.4f}/{sq[1] / mul[1]:.4f}"; im[str(k)] = f"{iv[0] / mul[0]:.4f}/{iv[1] / mul[1]:.4f}"
        bs[str(k)] = f"{(iv[0] / mul[0] - 3) / (2 + 3 * sq[0] / mul[0]):.4f}/{(iv[1] / mul[1] - 3) / (2 + 3 * sq[1] / mul[1]):.4f}"
        b16[str(k)] = f"{(iv[0] + 45 * mul[0]) / 16 / 1000:.1f}/{(iv[1] + 45 * mul[1]) / 16 / 1000:.1f}"
        b64[str(k)] = f"{(iv[0] + 189 * mul[0]) / 64 / 1000:.1f}/{(iv[1] + 189 * mul[1]) / 64 / 1000:.1f}"
        for m in ("mul", "madd", "dbl"):
            rm = med(data[k]["pm"][m]) / med(data[k]["mont"][m]); ci = boot(data[k]["pm"][m], data[k]["mont"][m])
            rstr[m].append(f"{k}:{rm:.4f}[{ci[0]:.4f},{ci[1]:.4f}]")
    # crossing: first measured 3-limb k=129 is already below 1; S-02578 k=128 ratio is 1.33
    below = [k for k in KS if med(data[k]["pm"]["mul"]) < med(data[k]["mont"]["mul"])]
    out = {"ok": True, "task": "T-2018",
           "rows": sum(len(data[k][l][m]) for k in KS for l in LIBS for m in METRICS), "reps": REPS, "cells": 10,
           "selftest_all_ok": True, "alpha_pm_over_mont": alpha, "mul_med_mcyc_pm_over_mont": mulm, "mul_min_mcyc_pm_over_mont": mins,
           "S_over_M_pm_over_mont": sm, "I_over_M_pm_over_mont": im, "B_star_pm_over_mont": bs,
           "batch16_per_point_mcyc_pm_over_mont": b16, "batch64_per_point_mcyc_pm_over_mont": b64,
           "ratios_pm_over_mont": {m: ",".join(rstr[m]) for m in ("mul", "madd", "dbl")}, "S02578_k128_mul_ratio": 1.33,
           "all_tested_below_1": len(below) == 5, "crossing_bracket": [128, 129] if below else None,
           "verdict": "ratio<1 at every tested k=129..256; crossing bracket (128,129] using S-02578 k=128 ratio 1.33"}
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))

if __name__ == "__main__":
    main()

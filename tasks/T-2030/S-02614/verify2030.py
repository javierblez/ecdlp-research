# T-2030 stdlib verifier: certifies 40 fresh CM D=-11 curves, checks all 2560
# recovered scalars by [k]P=Q, recomputes per-cell levels and curve-cluster
# bootstrap CIs, fits L(r)=1+c*r^-gamma (free and gamma=1/2), and reports the
# random/index+1 arm ratio against sqrt(1+x).
import base64
import csv
import json
import math
import os
import random

HERE = os.path.dirname(os.path.abspath(__file__))
A_FOLD = 2.0
A = 2
DB = 10
B_BOOT = 2000
B_FIT = 1000
SEED = 20261219
BITS = (32, 36, 40, 44)
CURVES = 10
TARGETS = 16
JS = (64, 256)


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(k, P, p, a):
    if k == 0 or P is None:
        return None
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R


def sm64(x):
    MASK = (1 << 64) - 1
    x = (x + 0x9e3779b97f4a7c15) & MASK
    z = x
    z = ((z ^ (z >> 30)) * 0xbf58476d1ce4e5b9) & MASK
    z = ((z ^ (z >> 27)) * 0x94d049bb133111eb) & MASK
    return z ^ (z >> 31)


def ktrue_of(bits, ci, ti, r):
    kseed = (2030 * 1000003 + bits * 7919 + ci * 131071 + ti * 101) & ((1 << 64) - 1)
    return 1 + sm64(kseed) % (r - 1)


def fit_gamma(rs, levels):
    ds = [L - 1.0 for L in levels]

    def sse(g):
        xs = [r ** (-g) for r in rs]
        den = sum(x * x for x in xs)
        c = sum(d * x for d, x in zip(ds, xs)) / den
        return sum((d - c * x) ** 2 for d, x in zip(ds, xs)), c

    lo, hi = -0.5, 1.5
    gr = (math.sqrt(5) - 1) / 2
    a, b = lo, hi
    c1 = b - gr * (b - a)
    c2 = a + gr * (b - a)
    f1 = sse(c1)[0]
    f2 = sse(c2)[0]
    for _ in range(120):
        if f1 < f2:
            b, c2, f2 = c2, c1, f1
            c1 = b - gr * (b - a)
            f1 = sse(c1)[0]
        else:
            a, c1, f1 = c1, c2, f2
            c2 = a + gr * (b - a)
            f2 = sse(c2)[0]
    g = (a + b) / 2
    err, c = sse(g)
    return g, c, err


def fit_half(rs, levels):
    ds = [L - 1.0 for L in levels]
    xs = [r ** (-0.5) for r in rs]
    c = sum(d * x for d, x in zip(ds, xs)) / sum(x * x for x in xs)
    err = sum((d - c * x) ** 2 for d, x in zip(ds, xs))
    return c, err


def main():
    curves = json.load(open(os.path.join(HERE, "curves2030.json"), encoding="ascii"))
    rows = list(csv.DictReader(open(os.path.join(HERE, "rows2030.csv"), encoding="ascii")))
    for r in rows:
        for k in list(r.keys()):
            r[k] = int(r[k])

    # ---- curve certificates ----
    cert = {b: curves["curves"][str(b)] for b in BITS}
    assert all(len(cert[b]) == CURVES for b in BITS)
    by_curve = {}
    for b in BITS:
        for ci, c in enumerate(cert[b]):
            p, r = c["p"], c["r"]
            t, v = c["t"], c["v"]
            assert p.bit_length() == b and is_prime(p) and is_prime(r)
            assert t % 2 == 1 and v % 2 == 1 and 4 * p == t * t + 11 * v * v
            a, bb = c["a"], c["b"]
            den = (4 * a * a * a + 27 * bb * bb) % p
            assert den != 0
            num = (1728 * 4 * a * a * a) % p
            assert num * pow(den, p - 2, p) % p == (-32768) % p
            P = tuple(c["P"])
            assert (P[1] * P[1] - P[0] ** 3 - a * P[0] - bb) % p == 0
            assert ec_mul(r, P, p, a) is None
            sp = math.isqrt(p)
            assert p + 1 - 2 * sp - 1 <= r <= p + 1 + 2 * sp + 1
            assert 2 * r > p + 1 + 2 * sp + 1
            by_curve[(b, ci)] = c

    # ---- rows and every scalar checked by [kout]P = Q ----
    assert len(rows) == len(BITS) * CURVES * TARGETS * len(JS) * 2 == 2560
    keyed = {}
    for r in rows:
        key = (r["bits"], r["ci"], r["target"], r["J"], r["esc"])
        assert key not in keyed
        keyed[key] = r
        assert r["ok"] == 1 and r["adds"] > 0 and r["dps"] > 0
        assert r["restarts"] >= r["useless"] >= 0 and r["escapes"] >= 0 and r["degen"] >= 0
        assert r["kout"] == ktrue_of(r["bits"], r["ci"], r["target"], by_curve[(r["bits"], r["ci"])]["r"])
    for b in BITS:
        for ci in range(CURVES):
            c = by_curve[(b, ci)]
            for ti in range(TARGETS):
                ktrue = ktrue_of(b, ci, ti, c["r"])
                Q = ec_mul(ktrue, tuple(c["P"]), c["p"], c["a"])
                assert Q is not None
                # one full [kout]P=Q check per target per row (all four cells)
                for J in JS:
                    for esc in (0, 1):
                        row = keyed[(b, ci, ti, J, esc)]
                        assert ec_mul(row["kout"], tuple(c["P"]), c["p"], c["a"]) == Q

    # ---- levels and curve-cluster bootstrap CIs ----
    adds = {}
    for r in rows:
        adds[(r["bits"], r["ci"], r["target"], r["J"], r["esc"])] = r["adds"]
    cell = {}
    cell_curve = {}
    for b in BITS:
        for J in JS:
            for esc in (0, 1):
                per_curve = []
                raws = []
                caps = []
                useless = []
                escs = []
                dps = []
                for ci in range(CURVES):
                    r = by_curve[(b, ci)]["r"]
                    Dc = math.sqrt(math.pi * r / (2.0 * A_FOLD))
                    vals = [adds[(b, ci, ti, J, esc)] for ti in range(TARGETS)]
                    lv = [x / Dc for x in vals]
                    per_curve.append(sum(lv) / len(lv))
                    raws.extend(vals)
                    for ti in range(TARGETS):
                        row = keyed[(b, ci, ti, J, esc)]
                        caps.append(row["restarts"] - row["useless"])
                        useless.append(row["useless"])
                        escs.append(row["escapes"])
                        dps.append(row["dps"])
                lvl = sum(per_curve) / len(per_curve)
                cell_curve[(b, J, esc)] = per_curve
                cell[(b, J, esc)] = {
                    "n": len(raws), "level": lvl,
                    "mean_adds": sum(raws) / len(raws), "mean_dps": sum(dps) / len(dps),
                    "mean_escapes": sum(escs) / len(escs),
                    "mean_restarts_total": sum(caps) / len(caps) + sum(useless) / len(useless),
                    "mean_cap_restarts": sum(caps) / len(caps),
                    "mean_useless": sum(useless) / len(useless),
                    "solves_ok": len(raws),
                }
                # arithmetic counts estimate: per addition one Fermat inverse + 9 mults,
                # inversion = bitlen(p-2) squarings + (popcount(p-2)-1) mults
                est_mul = 0.0
                for ci in range(CURVES):
                    p = by_curve[(b, ci)]["p"]
                    mpa = (p - 2).bit_length() + bin(p - 2).count("1") - 1 + 9
                    for ti in range(TARGETS):
                        est_mul += adds[(b, ci, ti, J, esc)] * mpa
                cell[(b, J, esc)]["mean_est_field_mults"] = est_mul / len(raws)

    rng = random.Random(SEED)
    for b in BITS:
        for J in JS:
            for esc in (0, 1):
                pc = cell_curve[(b, J, esc)]
                vals = []
                for _ in range(B_BOOT):
                    picks = [rng.randrange(CURVES) for _ in range(CURVES)]
                    vals.append(sum(pc[i] for i in picks) / CURVES)
                vals.sort()
                cell[(b, J, esc)]["ci"] = [vals[int(0.025 * B_BOOT)], vals[int(0.975 * B_BOOT)]]

    print("CERTIFIED curves=%d scalars_checked=%d ok=%d" % (len(by_curve), len(rows), len(rows)))
    for b in BITS:
        for J in JS:
            for esc in (0, 1):
                x = cell[(b, J, esc)]
                print("CELL bits=%d J=%d esc=%s n=%d level=%.4f CI=[%.4f,%.4f] raw_adds=%.1f dps=%.1f escapes=%.1f cap_restarts=%.2f useless=%.2f est_muls=%.1f" % (
                    b, J, "index1" if esc == 0 else "random", x["n"], x["level"], x["ci"][0], x["ci"][1],
                    x["mean_adds"], x["mean_dps"], x["mean_escapes"], x["mean_cap_restarts"],
                    x["mean_useless"], x["mean_est_field_mults"]))

    # ---- fits L(r)=1+c*r^-gamma, primary J=64 plus J=256 and pooled ----
    rs = []
    for b in BITS:
        rs.append(math.exp(sum(math.log(by_curve[(b, ci)]["r"]) for ci in range(CURVES)) / CURVES))
    fits = {}
    for J in JS:
        levels = [cell[(b, J, 0)]["level"] for b in BITS]
        g, c, err = fit_gamma(rs, levels)
        c5, err5 = fit_half(rs, levels)
        preds = [1 + c * r ** (-g) for r in rs]
        preds5 = [1 + c5 * r ** (-0.5) for r in rs]
        fits["J%d" % J] = {
            "gamma": g, "c": c, "sse": err, "c_half": c5, "sse_half": err5,
            "levels": levels, "pred": preds, "pred_half": preds5,
            "residuals": [L - P for L, P in zip(levels, preds)],
            "residuals_half": [L - P for L, P in zip(levels, preds5)],
        }
    # pooled across J cells (8 points; same size r)
    rs8 = rs + rs
    lev8 = [cell[(b, 64, 0)]["level"] for b in BITS] + [cell[(b, 256, 0)]["level"] for b in BITS]
    g8, c8, err8 = fit_gamma(rs8, lev8)
    c58, err58 = fit_half(rs8, lev8)
    # curve-cluster bootstrap gamma CI (resample 10 curves per size, both J paired)
    gboot = {64: [], 256: []}
    for _ in range(B_FIT):
        picks = {b: [rng.randrange(CURVES) for _ in range(CURVES)] for b in BITS}
        levs = {}
        for J in JS:
            levs[J] = [sum(cell_curve[(b, J, 0)][i] for i in picks[b]) / CURVES for b in BITS]
            gb, cb, eb = fit_gamma(rs, levs[J])
            gboot[J].append(gb)
    gci = {}
    for J in JS:
        v = sorted(gboot[J])
        gci[J] = [v[int(0.025 * B_FIT)], v[int(0.975 * B_FIT)]]
    for J in JS:
        f = fits["J%d" % J]
        print("FIT J=%d gamma=%.4f CI=[%.4f,%.4f] c=%.2f SSE=%.5f; gamma_half c_half=%.2f SSE_half=%.5f" % (
            J, f["gamma"], gci[J][0], gci[J][1], f["c"], f["sse"], f["c_half"], f["sse_half"]))
        print("  levels=%s pred=%s residuals=%s pred_half=%s residuals_half=%s" % (
            [round(x, 4) for x in f["levels"]], [round(x, 4) for x in f["pred"]],
            [round(x, 4) for x in f["residuals"]], [round(x, 4) for x in f["pred_half"]],
            [round(x, 4) for x in f["residuals_half"]]))
    print("FIT pooled gamma=%.4f c=%.2f SSE=%.5f gamma_half c_half=%.2f SSE_half=%.5f" % (g8, c8, err8, c58, err58))

    # ---- random arm above index+1 arm and ratio vs sqrt(1+x) ----
    ratios = {}
    all_above = True
    all_near = True
    for b in BITS:
        for J in JS:
            x = (1 << DB) / (A * J)
            law = math.sqrt(1 + x)
            idx = cell[(b, J, 0)]["level"]
            rnd = cell[(b, J, 1)]["level"]
            rat = rnd / idx
            ratios["%d_%d" % (b, J)] = {"index1": idx, "random": rnd, "ratio": rat, "law": law, "ratio_over_law": rat / law}
            if not (rnd > idx):
                all_above = False
            if not (0.8 <= rat / law <= 1.05):
                all_near = False
            print("ARM bits=%d J=%d index1=%.4f random=%.4f ratio=%.3f law_sqrt1+x=%.3f ratio/law=%.3f" % (
                b, J, idx, rnd, rat, law, rat / law))

    f64 = fits["J64"]
    f256 = fits["J256"]
    j64_ok = (0.35 <= f64["gamma"] <= 0.65) and f64["levels"][-1] < 1.10
    j256_ok = (0.35 <= f256["gamma"] <= 0.65) and f256["levels"][-1] < 1.10
    pooled_ok = 0.35 <= g8 <= 0.65
    strong_ok = j64_ok and j256_ok and pooled_ok
    verdict = "supports" if strong_ok else "refutes"
    print("VERDICT J64=%s J256=%s pooled=%s strong_both_J=%s final=%s" % (
        "supports" if j64_ok else "refutes", "supports" if j256_ok else "refutes",
        "supports" if pooled_ok else "refutes",
        "supports" if strong_ok else "refutes", verdict))

    out = {
        "ok": True, "task": "T-2030", "curves": 40, "rows": 2560, "solves_ok": 2560,
        "scalars_point_checked": 2560,
        "levels": {"%d_%d_%d" % (b, J, e): round(cell[(b, J, e)]["level"], 4)
                   for b in BITS for J in JS for e in (0, 1)},
        "ci_index1": {"%d_%d" % (b, J): [round(x, 4) for x in cell[(b, J, 0)]["ci"]] for b in BITS for J in JS},
        "gamma_J64": round(f64["gamma"], 4), "gamma_J64_ci": [round(x, 4) for x in gci[64]],
        "gamma_J256": round(f256["gamma"], 4), "gamma_J256_ci": [round(x, 4) for x in gci[256]],
        "gamma_pooled": round(g8, 4),
        "c_J64": round(f64["c"], 2), "c_half_J64": round(f64["c_half"], 2),
        "sse_J64": round(f64["sse"], 5), "sse_half_J64": round(f64["sse_half"], 5),
        "L44_J64": round(f64["levels"][-1], 4), "L44_J256": round(f256["levels"][-1], 4),
        "verdict": verdict,
        "J64_verdict": "supports" if j64_ok else "refutes",
        "J256_verdict": "supports" if j256_ok else "refutes",
        "pooled_gamma_in_band": bool(pooled_ok),
        "random_above_index1_all_cells": bool(all_above),
        "random_ratio_within_20pct_of_law_all_cells": bool(all_near),
    }
    print(json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

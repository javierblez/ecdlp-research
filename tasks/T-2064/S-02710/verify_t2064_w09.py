#!/usr/bin/env python3
"""T-2064 w09 stdlib verifier/analyzer (no peer code executed).
Arm A: refits shipped T-2052 per-curve D table (armA_D_my.json, extracted from S-02635 rows).
Arm B: certifies 15 curves, verifies all 14,400 recovered scalars [k]P=Q, recomputes D fits,
curve-cluster bootstrap CIs (2000 reps, seed 20261219), residuals, leave-one-DB-out, psi match.
Prints compact summary JSON; writes full results_t2064_w09.json.
"""
import base64, collections, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261219
REPS = 2000
WS = [1, 4, 16, 64]
LEVELS = {24: [6, 8, 10], 32: [10, 12, 14], 36: [12, 14, 16]}
TARGETS = {24: [1 / 64, 1 / 16, 1 / 4], 32: [1 / 64, 1 / 16, 1 / 4], 36: [1 / 64, 1 / 16, 1 / 4]}
ARM_A_DBS = [6, 8, 10, 12]


def mix64(z):
    M = 0xFFFFFFFFFFFFFFFF
    z = (z + 0x9E3779B97F4A7C15) & M
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M
    return (z ^ (z >> 31)) & M


def is_prime(n):
    if n < 2: return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0: return n == p
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0: continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else:
            return False
    return True


def pt_add(P, Q, p, a):
    # affine points as (x,y) or None for infinity
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(n, P, p, a):
    res = None; add = P
    while n > 0:
        if n & 1: res = pt_add(res, add, p, a)
        n >>= 1
        if n: add = pt_add(add, add, p, a)
    return res


def pct(v, q):
    h = (len(v) - 1) * q; lo = int(h); f = h - lo
    return v[lo] * (1 - f) + v[min(lo + 1, len(v) - 1)] * f


def ci_vals(vals):
    v = sorted(x for x in vals if x is not None)
    if not v: return [None, None]
    return [pct(v, 0.025), pct(v, 0.975)]


def fit_alpha(means, dbs, mode, idx):
    """means[(db,w,curve)] -> per-curve D; idx = list of curve indices (with replacement)."""
    bm = {}
    for w in WS:
        xs = [float(1 << db) for db in dbs]
        ys = [sum(means[(db, w, cv)] for cv in idx) / len(idx) for db in dbs]
        n = len(xs)
        if mode == "origin":
            den = sum(x * x for x in xs)
            b = sum(x * y for x, y in zip(xs, ys)) / den
        else:
            mx = sum(xs) / n; my = sum(ys) / n
            den = sum((x - mx) ** 2 for x in xs)
            b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / den if den > 0 else float("nan")
        if not (b == b and b > 0): return None
        bm[w] = b
    lx = [math.log(w) for w in WS]; ly = [math.log(bm[w]) for w in WS]
    mx = sum(lx) / 4; my = sum(ly) / 4
    slope = sum((x - mx) * (y - my) for x, y in zip(lx, ly)) / sum((x - mx) ** 2 for x in lx)
    return 1.0 + slope


def boot_alpha(means, dbs, mode, bits):
    rng = random.Random(SEED)
    vals = []
    for _ in range(REPS):
        idx = [rng.randrange(5) for _ in range(5)]
        a = fit_alpha(means, dbs, mode, idx)
        if a is not None: vals.append(a)
    return vals


def main():
    # ================= ARM B =================
    curves = []
    for ln in open(os.path.join(HERE, "curves_armB.tsv")).read().strip().split("\n")[1:]:
        f = ln.split("\t")
        curves.append({"bits": int(f[0]), "id": int(f[1]), "p": int(f[2]), "a": int(f[3]), "b": int(f[4]),
                       "r": int(f[5]), "px": int(f[6]), "py": int(f[7])})
    assert len(curves) == 15
    cby = {(c["bits"], c["id"]): c for c in curves}
    cert = {"curves": 0, "p_prime": 0, "r_prime": 0, "P_on_curve": 0, "rP_inf": 0}
    for c in curves:
        p = c["p"]; a = c["a"]; b = c["b"]; r = c["r"]; P = (c["px"], c["py"])
        okp = is_prime(p); okr = is_prime(r)
        onc = (P[1] * P[1] - P[0] ** 3 - a * P[0] - b) % p == 0
        rinf = scalar_mul(r, P, p, a) is None
        cert["curves"] += 1; cert["p_prime"] += okp; cert["r_prime"] += okr
        cert["P_on_curve"] += onc; cert["rP_inf"] += rinf
        assert okp and okr and onc and rinf, (c["bits"], c["id"])
    # psi match
    psi = {}
    maxdev_all = 0.0
    for bits in (24, 32, 36):
        det = []
        for db, tgt in zip(LEVELS[bits], TARGETS[bits]):
            devs = [abs(math.log2((2 ** db / math.sqrt(cby[(bits, i)]["r"])) / tgt)) for i in range(5)]
            det.append({"db": db, "target": tgt, "max_abs_log2_dev": max(devs)})
            maxdev_all = max(maxdev_all, max(devs))
        psi[bits] = det
    assert maxdev_all <= 0.25, maxdev_all
    # decode packed Arm B
    raw = lzma.decompress(base64.b85decode(open(os.path.join(HERE, "rows_armB_w09.lzma.b85"), "rb").read()))
    magic, l_kf, l_rd, l_en, l_cp = struct.unpack_from("<8sQQQQ", raw, 0)
    assert magic == b"T2064B01"
    off = 40
    kf_b = raw[off:off + 72000]; off += 72000
    rd_b = raw[off:off + 43200]; off += 43200
    sp_b = raw[off:off + 14400]; off += 14400
    fl_b = raw[off:off + 14400]; off += 14400
    assert l_kf == 72000 and l_rd == 43200

    def rvarints(buf, start, n):
        out = []; i = start
        for _ in range(n):
            v = 0; sh = 0
            while True:
                x = buf[i]; i += 1; v |= (x & 0x7f) << sh
                if not (x & 0x80): break
                sh += 7
            out.append(v)
        return out, i

    en, i1 = rvarints(raw, off, 14400); cp, i2 = rvarints(raw, i1, 14400)
    us, i3 = rvarints(raw, i2, 14400); dg, i4 = rvarints(raw, i3, 14400)
    assert i1 - off == l_en and i2 - i1 == l_cp and i4 == len(raw), (i1 - off, l_en, i2 - i1, l_cp, i4, len(raw))
    # iterate rows in packed order
    D = collections.defaultdict(list)
    bad_flags = 0; bad_adds = 0; scalar_checked = 0; scalar_bad = 0; rows_n = 0
    pos = 0
    for bits in (24, 32, 36):
        for cv in range(5):
            c = cby[(bits, cv)]
            p = c["p"]; a = c["a"]; r = c["r"]; P = (c["px"], c["py"])
            theory_unit = math.sqrt(math.pi * r / 2.0)
            for db in LEVELS[bits]:
                mask = (1 << db) - 1
                for w in WS:
                    for rep in range(80):
                        rounds = int.from_bytes(rd_b[pos * 3:pos * 3 + 3], "little")
                        kfound = int.from_bytes(kf_b[pos * 5:pos * 5 + 5], "little")
                        s = sp_b[pos]
                        flags = fl_b[pos]
                        rows_n += 1; pos += 1
                        if flags != 3: bad_flags += 1
                        if s < 1 or s > w: bad_adds += 1
                        adds = w * (rounds - 1) + s
                        D[(bits, db, w, cv)].append(rounds - theory_unit / w)
                        # scalar verification: ((kfound - kt) mod r) * P == O
                        kt = 1 + (mix64((bits ^ (cv << 16) ^ (rep << 8) ^ 0x7A6620640001)) % (r - 1))
                        scalar_checked += 1
                        if scalar_mul((kfound - kt) % r, P, p, a) is not None:
                            scalar_bad += 1
    assert rows_n == 14400 and pos == 14400
    Dm = {k: sum(v) / len(v) for k, v in D.items()}
    # coverage check
    for bits in (24, 32, 36):
        for db in LEVELS[bits]:
            for w in WS:
                for cv in range(5):
                    assert len(D[(bits, db, w, cv)]) == 80

    def means_sub(bits, idx):
        return {(db, w, cv): Dm[(bits, db, w, cv)] for db in LEVELS[bits] for w in WS for cv in range(5)}

    armB = {"certification": cert, "psi": psi, "psi_max_abs_log2_dev": maxdev_all,
            "rows": rows_n, "bad_flags": bad_flags, "bad_adds": bad_adds,
            "scalar_checked": scalar_checked, "scalar_bad": scalar_bad,
            "degenerate_hits": sum(dg), "cap_restarts": sum(cp), "useless": sum(us), "entries": sum(en),
            "fits": {}, "residuals": {}, "loo": {}}
    sub = {bits: means_sub(bits, None) for bits in (24, 32, 36)}
    for mode in ("origin", "intercept"):
        fits = {}
        for bits in (24, 32, 36):
            pt = fit_alpha(sub[bits], LEVELS[bits], mode, [0, 1, 2, 3, 4])
            vals = boot_alpha(sub[bits], LEVELS[bits], mode, bits)
            fits[str(bits)] = {"alpha": pt, "gamma": pt - 1.0, "ci_alpha": ci_vals(vals), "valid_boot": len(vals)}
        armB["fits"][mode] = fits
    # pairwise alpha diffs (paired curve resample across the two bit sizes)
    for mode in ("origin", "intercept"):
        diffs = {}
        for b1, b2 in ((36, 24), (36, 32), (32, 24)):
            rng = random.Random(SEED); vals = []
            for _ in range(REPS):
                idx = [rng.randrange(5) for _ in range(5)]
                a1 = fit_alpha(sub[b1], LEVELS[b1], mode, idx); a2 = fit_alpha(sub[b2], LEVELS[b2], mode, idx)
                if a1 is not None and a2 is not None: vals.append(a1 - a2)
            pt = fit_alpha(sub[b1], LEVELS[b1], mode, [0, 1, 2, 3, 4]) - fit_alpha(sub[b2], LEVELS[b2], mode, [0, 1, 2, 3, 4])
            diffs["%d-%d" % (b1, b2)] = {"diff": pt, "ci": ci_vals(vals), "valid_boot": len(vals)}
        armB["fits"][mode + "_diffs"] = diffs
    # residuals of cell-mean D around fit
    for mode in ("origin", "intercept"):
        for bits in (24, 32, 36):
            table = {}
            for w in WS:
                xs = [float(1 << db) for db in LEVELS[bits]]
                ys = [sum(Dm[(bits, db, w, cv)] for cv in range(5)) / 5.0 for db in LEVELS[bits]]
                n = len(xs)
                if mode == "origin":
                    bb = sum(x * y for x, y in zip(xs, ys)) / sum(x * x for x in xs); aa = 0.0
                else:
                    mx = sum(xs) / n; my = sum(ys) / n
                    bb = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
                    aa = my - bb * mx
                for db in LEVELS[bits]:
                    x = float(1 << db)
                    pred = aa + bb * x
                    obs = sum(Dm[(bits, db, w, cv)] for cv in range(5)) / 5.0
                    table["w%d_db%d" % (w, db)] = {"mean_D": obs, "pred": pred, "resid": obs - pred}
            armB["residuals"]["%s_%d" % (mode, bits)] = table
    # leave-one-DB-out
    for mode in ("origin", "intercept"):
        for bits in (24, 32, 36):
            per = {}
            for omit in LEVELS[bits]:
                dbs = [d for d in LEVELS[bits] if d != omit]
                per[str(omit)] = {"alpha": fit_alpha(sub[bits], dbs, mode, [0, 1, 2, 3, 4]),
                                  "gamma": (fit_alpha(sub[bits], dbs, mode, [0, 1, 2, 3, 4]) - 1.0),
                                  "dbs": dbs}
            armB["loo"].setdefault(mode, {})[str(bits)] = per

    # ================= ARM A =================
    ad = json.load(open(os.path.join(HERE, "armA_D_my.json")))
    roots = {int(k): v for k, v in ad["roots_mean_sqrt_r"].items()}
    AD = {}
    for k, v in ad["D_curve"].items():
        bits, db, w, cv = map(int, k.split("_"))
        AD[(bits, db, w, cv)] = v
    armA = {"source": ad["source"], "rows": ad["rows"], "bad_rows": ad["bad_rows"],
            "roots_mean_sqrt_r": ad["roots_mean_sqrt_r"], "fits": {}, "psi_le_1_16": {}, "loo": {}, "residuals": {}}
    subA = {bits: {(db, w, cv): AD[(bits, db, w, cv)] for db in ARM_A_DBS for w in WS for cv in range(5)} for bits in (24, 32, 36)}
    for mode in ("origin", "intercept"):
        for name, dbs in (("allDB", ARM_A_DBS), ("noDB12", [6, 8, 10])):
            fits = {}
            for bits in (24, 32, 36):
                pt = fit_alpha(subA[bits], dbs, mode, [0, 1, 2, 3, 4])
                vals = boot_alpha(subA[bits], dbs, mode, bits)
                fits[str(bits)] = {"alpha": pt, "gamma": (pt - 1.0 if pt is not None else None),
                                   "ci_alpha": ci_vals(vals), "valid_boot": len(vals)}
            armA["fits"]["%s_%s" % (name, mode)] = fits
    for mode in ("origin", "intercept"):
        for bits in (24, 32, 36):
            dbs = [d for d in ARM_A_DBS if (1 << d) / roots[bits] <= 1 / 16.0]
            if len(dbs) >= 2:
                pt = fit_alpha(subA[bits], dbs, mode, [0, 1, 2, 3, 4])
                vals = boot_alpha(subA[bits], dbs, mode, bits)
                armA["psi_le_1_16"].setdefault(mode, {})[str(bits)] = {"dbs": dbs, "alpha": pt,
                    "gamma": pt - 1.0, "ci_alpha": ci_vals(vals), "valid_boot": len(vals)}
            else:
                armA["psi_le_1_16"].setdefault(mode, {})[str(bits)] = {"dbs": dbs, "alpha": None, "gamma": None,
                    "ci_alpha": None, "note": "fewer than 2 DB values with 2^DB/mean_sqrt(r) <= 1/16; cannot fit"}
    for mode in ("origin", "intercept"):
        for bits in (24, 32, 36):
            per = {}
            for omit in ARM_A_DBS:
                dbs = [d for d in ARM_A_DBS if d != omit]
                pt = fit_alpha(subA[bits], dbs, mode, [0, 1, 2, 3, 4])
                per[str(omit)] = {"alpha": pt, "gamma": (pt - 1.0 if pt is not None else None), "dbs": dbs}
            armA["loo"].setdefault(mode, {})[str(bits)] = per
    for mode in ("origin", "intercept"):
        for bits in (24, 32, 36):
            table = {}
            for w in WS:
                xs = [float(1 << db) for db in ARM_A_DBS]
                ys = [sum(AD[(bits, db, w, cv)] for cv in range(5)) / 5.0 for db in ARM_A_DBS]
                n = len(xs)
                if mode == "origin":
                    bb = sum(x * y for x, y in zip(xs, ys)) / sum(x * x for x in xs); aa = 0.0
                else:
                    mx = sum(xs) / n; my = sum(ys) / n
                    bb = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
                    aa = my - bb * mx
                for db in ARM_A_DBS:
                    pred = aa + bb * (1 << db)
                    table["w%d_db%d" % (w, db)] = {"mean_D": ys[ARM_A_DBS.index(db)], "pred": pred,
                                                   "resid": ys[ARM_A_DBS.index(db)] - pred}
            armA["residuals"]["%s_%d" % (mode, bits)] = table

    # ================= verdict =================
    ib = armB["fits"]["intercept"]
    oB = armB["fits"]["origin"]
    def in01(x): return x is not None and 0.0 < x < 1.0
    support_intercept = all(in01(ib[str(b)]["alpha"]) for b in (24, 32, 36)) and \
        all(ib[str(b)]["gamma"] > -1.0 for b in (24, 32, 36)) and \
        all(v["ci"][0] is not None and v["ci"][0] <= 0.0 <= v["ci"][1] for v in armB["fits"]["intercept_diffs"].values())
    support_origin = all(in01(oB[str(b)]["alpha"]) for b in (24, 32, 36)) and \
        all(v["ci"][0] is not None and v["ci"][0] <= 0.0 <= v["ci"][1] for v in armB["fits"]["origin_diffs"].values())
    refute = []
    if not (ib["24"]["alpha"] is not None and ib["24"]["alpha"] > 0):
        refute.append("intercept_alpha24_nonpositive")
    if any(not in01(ib[str(b)]["alpha"]) for b in (24, 32, 36)):
        refute.append("intercept_alpha_not_in_0_1")
    for k, v in armB["fits"]["intercept_diffs"].items():
        if not (v["ci"][0] is not None and v["ci"][0] <= 0.0 <= v["ci"][1]):
            refute.append("intercept_diff_CI_excludes_0:" + k)
    verdict = "refutes" if refute else ("supports" if support_intercept else "inconclusive")

    def r4(x): return None if x is None else round(x, 4)
    def r3(x): return None if x is None else round(x, 3)
    summary = {
        "ok": True, "task": "T-2064", "armB_rows": rows_n, "curves_certified": cert["curves"],
        "scalar_verified": scalar_checked - scalar_bad, "scalar_bad": scalar_bad,
        "psi_max_abs_log2_dev": r4(maxdev_all),
        "armB_origin_alpha": {str(b): r4(oB[str(b)]["alpha"]) for b in (24, 32, 36)},
        "armB_origin_ci": {str(b): [r4(x) for x in oB[str(b)]["ci_alpha"]] for b in (24, 32, 36)},
        "armB_intercept_alpha": {str(b): r4(ib[str(b)]["alpha"]) for b in (24, 32, 36)},
        "armB_intercept_ci": {str(b): [r4(x) for x in ib[str(b)]["ci_alpha"]] for b in (24, 32, 36)},
        "armB_intercept_diff_36_24": [r4(x) for x in armB["fits"]["intercept_diffs"]["36-24"]["ci"]],
        "armB_intercept_diff_36_32": [r4(x) for x in armB["fits"]["intercept_diffs"]["36-32"]["ci"]],
        "armB_intercept_diff_32_24": [r4(x) for x in armB["fits"]["intercept_diffs"]["32-24"]["ci"]],
        "armB_origin_diff_36_24": [r4(x) for x in armB["fits"]["origin_diffs"]["36-24"]["ci"]],
        "armB_origin_diff_36_32": [r4(x) for x in armB["fits"]["origin_diffs"]["36-32"]["ci"]],
        "armB_origin_diff_32_24": [r4(x) for x in armB["fits"]["origin_diffs"]["32-24"]["ci"]],
        "armA_allDB_origin_alpha": {str(b): r4(armA["fits"]["allDB_origin"][str(b)]["alpha"]) for b in (24, 32, 36)},
        "armA_allDB_origin_ci": {str(b): [r4(x) for x in armA["fits"]["allDB_origin"][str(b)]["ci_alpha"]] for b in (24, 32, 36)},
        "armA_allDB_intercept_alpha": {str(b): r4(armA["fits"]["allDB_intercept"][str(b)]["alpha"]) for b in (24, 32, 36)},
        "armA_allDB_intercept_ci": {str(b): [r4(x) for x in armA["fits"]["allDB_intercept"][str(b)]["ci_alpha"]] for b in (24, 32, 36)},
        "armA_noDB12_origin_alpha": {str(b): r4(armA["fits"]["noDB12_origin"][str(b)]["alpha"]) for b in (24, 32, 36)},
        "armA_noDB12_intercept_alpha": {str(b): r4(armA["fits"]["noDB12_intercept"][str(b)]["alpha"]) for b in (24, 32, 36)},
        "verdict": verdict,
    }
    full = {"task": "T-2064", "model": "DP-rho end-game exponent; group-operation and lockstep-round counts only; no wall-clock claim; no o(sqrt(r)) claim",
            "armB": armB, "armA": armA, "verdict": {"outcome": verdict, "refute_reasons": refute,
            "support_intercept_free": support_intercept, "support_through_origin": support_origin,
            "rule": "supports if matched-density free-intercept alpha in (0,1) at all bit sizes, gamma>-1, and all pairwise intercept alpha-difference 95% CIs contain 0; refuted if intercept alpha_24<=0, any intercept alpha outside (0,1), or any pairwise intercept diff CI excludes 0"},
            "summary": summary}
    json.dump(full, open(os.path.join(HERE, "results_t2064_w09.json"), "w", encoding="ascii"), separators=(",", ":"), sort_keys=True)
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()

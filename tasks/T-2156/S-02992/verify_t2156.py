#!/usr/bin/env python3
"""Standalone stdlib verifier for T-2156: Deterministic end-game scaling across m=1..64.
Recomputes curve/target certifications, calibration gate, all 42 cells (m in {1,2,4,8,16,32,64}
x DB in {14,16,18} x {det, rand}), per-curve and pooled slopes on log(x) with curve-cluster
95% bootstrap CIs, single vs broken power-law fits (breaks at m=8,16,32), adjacent local
exponents, eg_eff/eg(m) fits, beta_ratio = beta_rand - beta_det, and explicit verdict.
"""
import base64, hashlib, json, lzma, math, os, random, struct, sys

C_CONST = math.sqrt(math.pi / 4.0)
W_VAL = 64.0
LOG16 = math.log(16.0)
M_LADDER = (1, 2, 4, 8, 16, 32, 64)
DBS = (14, 16, 18)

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

def ec_add(P, Q, p, a=0):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)

def ec_mul(k, P, p, a=0):
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R

def mean_f(xs):
    return math.fsum(xs) / float(len(xs))

def pct(sorted_vals, q):
    n = len(sorted_vals)
    pos = (n - 1) * q
    lo = int(pos)
    hi = min(n - 1, lo + 1)
    if lo == hi:
        return sorted_vals[lo]
    return sorted_vals[lo] + (sorted_vals[hi] - sorted_vals[lo]) * (pos - lo)

def ci95(vals):
    sv = sorted(vals)
    return [round(pct(sv, 0.025), 4), round(pct(sv, 0.975), 4)]

def pred_cost(m, db, em, inv_sr):
    eg = W_VAL * (1 << db) * inv_sr
    x = (1 << db) / 512.0
    return C_CONST * math.sqrt(m) * (math.sqrt(1.0 + x) if em == 1 else 1.0) + eg

def fit_ols(X, y):
    n = len(y)
    p = len(X[0])
    A = [[math.fsum(X[i][r] * X[i][c] for i in range(n)) for c in range(p)] for r in range(p)]
    rhs = [math.fsum(X[i][r] * y[i] for i in range(n)) for r in range(p)]
    for col in range(p):
        piv = max(range(col, p), key=lambda r: abs(A[r][col]))
        A[col], A[piv] = A[piv], A[col]
        rhs[col], rhs[piv] = rhs[piv], rhs[col]
        for r in range(col + 1, p):
            f = A[r][col] / A[col][col]
            for c in range(col, p):
                A[r][c] -= f * A[col][c]
            rhs[r] -= f * rhs[col]
    b = [0.0] * p
    for r in range(p - 1, -1, -1):
        b[r] = (rhs[r] - math.fsum(A[r][c] * b[c] for c in range(r + 1, p))) / A[r][r]
    sse = math.fsum((y[i] - math.fsum(X[i][c] * b[c] for c in range(p))) ** 2 for i in range(n))
    ybar = mean_f(y)
    sst = math.fsum((yi - ybar) ** 2 for yi in y)
    r2 = 1.0 - sse / sst
    aic = n * math.log(sse / n) + 2.0 * p
    aicc = aic + (2.0 * p * (p + 1.0)) / (n - p - 1.0)
    return b, sse, r2, aic, aicc

def fit_eg_eff_law(ms, vals):
    # Fit eg_eff/eg(m) = 1 - a * m^(-gamma_eff) over grid gamma_eff in [0.005, 2.000]
    best = None
    ys = [1.0 - vals[m] for m in ms]
    for gi in range(5, 2001, 5):
        ge = gi * 0.001
        xs = [m ** (-ge) for m in ms]
        a_hat = math.fsum(x * y for x, y in zip(xs, ys)) / math.fsum(x * x for x in xs)
        sse = math.fsum((y - a_hat * x) ** 2 for x, y in zip(xs, ys))
        if best is None or sse < best[0]:
            best = (sse, a_hat, ge)
    # Refine around best gamma_eff to 0.001
    g0 = int(round(best[2] * 1000))
    for gi in range(max(1, g0 - 5), min(2000, g0 + 6)):
        ge = gi * 0.001
        xs = [m ** (-ge) for m in ms]
        a_hat = math.fsum(x * y for x, y in zip(xs, ys)) / math.fsum(x * x for x in xs)
        sse = math.fsum((y - a_hat * x) ** 2 for x, y in zip(xs, ys))
        if sse < best[0]:
            best = (sse, a_hat, ge)
    sse, a_hat, ge = best
    ybar = mean_f([vals[m] for m in ms])
    sst = math.fsum((vals[m] - ybar) ** 2 for m in ms)
    r2 = 1.0 - sse / sst
    return {"a": round(a_hat, 4), "gamma_eff": round(ge, 4), "r2": round(r2, 4)}

def main():
    base = os.path.dirname(os.path.abspath(__file__))
    pack_path = os.path.join(base, "data_t2156.lzma.b85")
    pack_txt = open(pack_path, "r", encoding="ascii").read()
    pack_sha = hashlib.sha256(pack_txt.encode("ascii")).hexdigest()
    blob = lzma.decompress(base64.b85decode("".join(pack_txt.split())))

    meta_len = struct.unpack_from("<I", blob, 0)[0]
    meta = json.loads(blob[4 : 4 + meta_len].decode("utf-8"))
    assert meta["format"] == "T2156_PACK_V1"
    n_c_rows = meta["n_c_rows"]
    raw699_len = meta["raw699_len"]
    col_off = 4 + meta_len
    raw699_off = len(blob) - raw699_len
    raw699 = blob[raw699_off:]
    assert hashlib.sha256(raw699).hexdigest() == meta["s02699_pack_sha256"]

    # 1. Certify all 10 c0..c9 curves and 160 targets [k]P == Q
    curves_c = {}
    for row in meta["curves_c"]:
        idx, p, c, b_coeff, r, px, py = row
        assert p == (1 << 44) - c and is_prime(p) and is_prime(r)
        assert (py * py - (px ** 3 + b_coeff)) % p == 0
        assert r * r > 16 * p and ec_mul(r, (px, py), p, 0) is None
        curves_c[idx] = (p, c, b_coeff, r, px, py)

    targets_ok = 0
    for ci, ti, qx, qy, seed, krec in meta["targets_c"]:
        p, _, _, r, px, py = curves_c[ci]
        assert 1 <= krec < r
        assert ec_mul(krec, (px, py), p, 0) == (qx, qy)
        targets_ok += 1
    assert targets_ok == 160

    # 2. Unpack all 6,240 c0..c9 rows
    off = col_off
    cols = []
    for fmt in ("B", "B", "B", "B", "B", "B", "<Q", "<I", "<H", "<H"):
        sz = struct.calcsize(fmt)
        arr = [struct.unpack_from(fmt, blob, off + i * sz)[0] for i in range(n_c_rows)]
        off += n_c_rows * sz
        cols.append(arr)
    assert off == raw699_off

    src_col, ci_col, ti_col, m_col, db_col, em_col, adds_col, esc_col, cap_col, br_col = cols
    sr_c = {ci: math.sqrt(curves_c[ci][3]) for ci in range(10)}
    inv_sr_c = mean_f([1.0 / sr_c[ci] for ci in range(10)])

    # Group c0..c9 per-curve cell means
    c_sums = {}
    c_cnts = {}
    cell_diag_c = {}
    fresh_rows = 0
    reused_s02983_rows = 0
    total_caps_c = 0
    for i in range(n_c_rows):
        src = src_col[i]
        if src == 1:
            fresh_rows += 1
        else:
            reused_s02983_rows += 1
        ci = ci_col[i]
        key = (m_col[i], db_col[i], em_col[i])
        ck = (key, ci)
        c_sums[ck] = c_sums.get(ck, 0) + adds_col[i]
        c_cnts[ck] = c_cnts.get(ck, 0) + 1
        d = cell_diag_c.setdefault(key, [0, 0, 0, 0])
        d[0] += adds_col[i]
        d[1] += esc_col[i]
        d[2] += cap_col[i]
        d[3] += 1
        total_caps_c += cap_col[i]

    assert fresh_rows == 2880 and reused_s02983_rows == 3360

    # 3. Certify all 20 S-02699 curves, 160 targets [k]P == Q, and unpack m=16,64 per-curve sums
    assert raw699[:8] == b"T2077D1\0"
    p699 = 8
    curves_699 = []
    sr_699 = []
    for ci in range(20):
        vals = [int.from_bytes(raw699[p699 + 6 * k : p699 + 6 * k + 6], "little") for k in range(14)]
        p699 += 84
        p, a, b_c, r, px, py = vals[:6]
        ns = vals[6:]
        assert (1 << 43) < p < (1 << 44) and (1 << 43) < r < (1 << 44)
        assert is_prime(p) and is_prime(r)
        assert (4 * a * a * a + 27 * b_c * b_c) % p != 0
        assert (py * py - (px ** 3 + a * px + b_c)) % p == 0
        assert r * r > 16 * p and ec_mul(r, (px, py), p, a) is None
        curves_699.append((p, a, b_c, r, px, py, ns))
        sr_699.append(math.sqrt(r))
    inv_sr_699 = mean_f([1.0 / s for s in sr_699])

    cells_699_order = [(m, db, em) for m in (64, 16) for db in (14, 16, 18) for em in (2, 1)]
    c_means_699 = {cell: [] for cell in cells_699_order}
    for ci in range(20):
        for cell in cells_699_order:
            sv = 0
            for j in range(5):
                sv |= raw699[p699 + j] << (8 * j)
            p699 += 5
            c_means_699[cell].append(sv / 8.0 / sr_699[ci])

    diag_699 = {}
    for cell in cells_699_order:
        cap = int.from_bytes(raw699[p699 : p699 + 4], "little"); p699 += 4
        rows_n = int.from_bytes(raw699[p699 : p699 + 2], "little"); p699 += 2
        esc = int.from_bytes(raw699[p699 : p699 + 4], "little"); p699 += 4
        p699 += 12  # mu, fn, fd
        diag_699[cell] = (cap, rows_n, esc)

    krec_699_ok = 0
    for inst in range(160):
        krec = int.from_bytes(raw699[p699 : p699 + 6], "little"); p699 += 6
        ci, ti = inst // 8, inst % 8
        p, a, b_c, r, px, py, ns = curves_699[ci]
        assert krec == ns[ti] and 1 <= krec < r
        Q = ec_mul(krec, (px, py), p, a)
        assert Q is not None and (Q[1] * Q[1] - (Q[0] ** 3 + a * Q[0] + b_c)) % p == 0
        krec_699_ok += 1
    assert krec_699_ok == 160

    # 4. Calibration gate check (S-02722 det m in {1,4,16}, S-02699 m=16 rand, S-02699 m in {16,64} det via calib480)
    cal480_means = {}
    for m in (16, 64):
        for db in DBS:
            vals = [s_add / 48.0 / sr_c[ci] for (mm, ddb, ci, s_add) in meta["calib480"] if mm == m and ddb == db]
            cal480_means[(m, db)] = mean_f(vals)

    ref_s02722_det = {
        (1, 14): 1.0594, (1, 16): 1.4598, (1, 18): 2.1737,
        (4, 14): 2.0348, (4, 16): 2.5632, (4, 18): 3.6701,
        (16, 14): 4.0071, (16, 16): 4.7792, (16, 18): 6.3446,
    }
    ref_s02699_m16_rand = {(16, 14): 20.419, (16, 16): 39.616, (16, 18): 83.461}
    ref_s02699_det = {
        (16, 14): 3.861, (16, 16): 4.815, (16, 18): 6.524,
        (64, 14): 7.609, (64, 16): 8.666, (64, 18): 11.682,
    }

    err_722_det = []
    for (m, db), rv in ref_s02722_det.items():
        ours = cal480_means[(m, db)] if m == 16 else mean_f([c_sums[((m, db, 2), ci)] / 16.0 / sr_c[ci] for ci in range(10)])
        err_722_det.append(100.0 * (ours - rv) / rv)

    err_699_m16_r = []
    for (m, db), rv in ref_s02699_m16_rand.items():
        ours = mean_f([c_sums[((m, db, 1), ci)] / 16.0 / sr_c[ci] for ci in range(10)])
        err_699_m16_r.append(100.0 * (ours - rv) / rv)

    err_699_det = [100.0 * (cal480_means[k] - rv) / rv for k, rv in ref_s02699_det.items()]

    calib_gate = {
        "s02722_det_max_abs_pct": round(max(abs(e) for e in err_722_det), 2),
        "s02722_det_mean_abs_pct": round(mean_f([abs(e) for e in err_722_det]), 2),
        "s02699_m16_rand_max_abs_pct": round(max(abs(e) for e in err_699_m16_r), 2),
        "s02699_det_mean_pct": round(mean_f(err_699_det), 2),
        "pass_s02722_det_3pct": all(abs(e) <= 3.0 for e in err_722_det),
        "pass_s02699_m16_rand_3pct": all(abs(e) <= 3.0 for e in err_699_m16_r),
        "pass_s02699_det_mean_3pct": abs(mean_f(err_699_det)) <= 3.0,
    }

    # 5. Assemble primary 7-level m-ladder (m in {1,2,4,8,16,32} from c0..c9; m=64 from verified S-02699)
    def curve_vec(m, db, em):
        if m == 64:
            return c_means_699[(64, db, em)], inv_sr_699
        return [c_sums[((m, db, em), ci)] / 16.0 / sr_c[ci] for ci in range(10)], inv_sr_c

    B_BOOT = 2000
    rng = random.Random(20261220)
    idx10 = [[rng.randrange(10) for _ in range(10)] for _ in range(B_BOOT)]
    idx20 = [[rng.randrange(20) for _ in range(20)] for _ in range(B_BOOT)]

    per_m = {}
    betas_det = {}
    eg_dif_map = {}
    eg_anc_map = {}
    boot_bdet = {m: [] for m in M_LADDER}
    boot_brand = {m: [] for m in M_LADDER}
    boot_bratio = {m: [] for m in M_LADDER}
    boot_eg_dif = {m: [] for m in M_LADDER}

    for m in M_LADDER:
        idxs = idx20 if m == 64 else idx10
        nc = 20 if m == 64 else 10
        vd = {}; vr = {}; isr = None
        for db in DBS:
            vd[db], isr = curve_vec(m, db, 2)
            vr[db], _ = curve_vec(m, db, 1)
        cd = {db: mean_f(vd[db]) for db in DBS}
        cr = {db: mean_f(vr[db]) for db in DBS}
        egs = {db: W_VAL * (1 << db) * isr for db in DBS}
        rd = {db: math.log(cd[db] / pred_cost(m, db, 2, isr)) for db in DBS}
        rr = {db: math.log(cr[db] / pred_cost(m, db, 1, isr)) for db in DBS}
        bd = (rd[18] - rd[14]) / LOG16
        br = (rr[18] - rr[14]) / LOG16
        betas_det[m] = bd

        neg_d = sum(1 for a, c in zip(vd[14], vd[18])
                    if math.log(c / pred_cost(m, 18, 2, isr)) < math.log(a / pred_cost(m, 14, 2, isr)))
        neg_r = sum(1 for a, c in zip(vr[14], vr[18])
                    if math.log(c / pred_cost(m, 18, 1, isr)) < math.log(a / pred_cost(m, 14, 1, isr)))

        eg_dif = (cd[18] - cd[14]) / (egs[18] - egs[14])
        eg_anc = math.fsum(egs[db] * (cd[db] - C_CONST * math.sqrt(m)) for db in DBS) / math.fsum(egs[db] ** 2 for db in DBS)
        eg_dif_map[m] = eg_dif
        eg_anc_map[m] = eg_anc

        p14_d, p18_d = pred_cost(m, 14, 2, isr), pred_cost(m, 18, 2, isr)
        p14_r, p18_r = pred_cost(m, 14, 1, isr), pred_cost(m, 18, 1, isr)
        deg_18_14 = egs[18] - egs[14]
        for ix in idxs:
            md14 = mean_f([vd[14][j] for j in ix])
            md18 = mean_f([vd[18][j] for j in ix])
            mr14 = mean_f([vr[14][j] for j in ix])
            mr18 = mean_f([vr[18][j] for j in ix])
            bd_b = (math.log(md18 / p18_d) - math.log(md14 / p14_d)) / LOG16
            br_b = (math.log(mr18 / p18_r) - math.log(mr14 / p14_r)) / LOG16
            boot_bdet[m].append(bd_b)
            boot_brand[m].append(br_b)
            boot_bratio[m].append(br_b - bd_b)
            boot_eg_dif[m].append((md18 - md14) / deg_18_14)

        per_m[f"m{m}"] = {
            "det_costs": [round(cd[14], 4), round(cd[16], 4), round(cd[18], 4)],
            "rand_costs": [round(cr[14], 3), round(cr[16], 3), round(cr[18], 3)],
            "beta_det": round(bd, 5),
            "beta_det_ci95": ci95(boot_bdet[m]),
            "det_neg_frac": f"{neg_d}/{nc}",
            "beta_rand": round(br, 5),
            "beta_rand_ci95": ci95(boot_brand[m]),
            "rand_neg_frac": f"{neg_r}/{nc}",
            "beta_ratio": round(br - bd, 5),
            "beta_ratio_ci95": ci95(boot_bratio[m]),
            "eg_eff_dif": round(eg_dif, 4),
            "eg_eff_dif_ci95": ci95(boot_eg_dif[m]),
            "eg_eff_anc": round(eg_anc, 4),
        }

    # 6. Adjacent local exponents & single vs broken power-law fits on log|beta_det(m)| vs log(m)
    local_exps = {}
    for a, bm in zip(M_LADDER[:-1], M_LADDER[1:]):
        loc = -math.log(abs(betas_det[bm]) / abs(betas_det[a])) / math.log(bm / a)
        local_exps[f"{a}_{bm}"] = round(loc, 4)

    us = [math.log(m) for m in M_LADDER]
    vs = [math.log(abs(betas_det[m])) for m in M_LADDER]
    X_single = [[1.0, -u] for u in us]
    b_s, sse_s, r2_s, aic_s, aicc_s = fit_ols(X_single, vs)

    models = {
        "single": {
            "c": round(math.exp(b_s[0]), 4),
            "gamma": round(b_s[1], 4),
            "r2": round(r2_s, 5),
            "aic": round(aic_s, 3),
            "aicc": round(aicc_s, 3),
        }
    }

    for mb in (8, 16, 32):
        ub = math.log(mb)
        Xb = [[1.0, -u, -max(0.0, u - ub)] for u in us]
        bb, sseb, r2b, aicb, aiccb = fit_ols(Xb, vs)
        # Bootstrap CIs across valid resamples where all 7 beta_det < 0
        bg1 = []; bg2 = []; bdg = []; bdaic = []
        for bi in range(B_BOOT):
            bds = [boot_bdet[m][bi] for m in M_LADDER]
            if not all(v < 0.0 for v in bds):
                continue
            vb = [math.log(-v) for v in bds]
            _, _, _, aic_s_b, _ = fit_ols(X_single, vb)
            bb_b, _, _, aic_b_b, _ = fit_ols(Xb, vb)
            bg1.append(bb_b[1])
            bg2.append(bb_b[1] + bb_b[2])
            bdg.append(bb_b[2])
            bdaic.append(aic_b_b - aic_s_b)
        models[f"broken_m{mb}"] = {
            "c": round(math.exp(bb[0]), 4),
            "g1": round(bb[1], 4),
            "g2": round(bb[1] + bb[2], 4),
            "dg": round(bb[2], 4),
            "dg_ci95": ci95(bdg),
            "r2": round(r2b, 5),
            "aic": round(aicb, 3),
            "daic": round(aicb - aic_s, 3),
            "daic_ci95": ci95(bdaic),
            "aicc": round(aiccb, 3),
            "daicc": round(aiccb - aicc_s, 3),
            "boot_valid": len(bdg),
        }

    # 7. Fit eg_eff/eg(m) = 1 - a * m^(-gamma_eff)
    eg_fits = {
        "delta_slope": fit_eg_eff_law(M_LADDER, eg_dif_map),
        "c_sqrtr_anchored": fit_eg_eff_law(M_LADDER, eg_anc_map),
    }
    eg_monotone_dif = all(eg_dif_map[a] < eg_dif_map[bm] for a, bm in zip(M_LADDER[:-1], M_LADDER[1:]))

    # 8. Verdict
    best_b = models["broken_m16"]
    supports = (
        calib_gate["pass_s02722_det_3pct"]
        and calib_gate["pass_s02699_m16_rand_3pct"]
        and best_b["daic"] < -10.0
        and best_b["daicc"] < -5.0
        and best_b["dg_ci95"][0] > 0.0
        and eg_monotone_dif
        and eg_dif_map[1] < 0.5
    )
    verdict = "supports" if supports else "inconclusive"

    out = {
        "ok": True,
        "task": "T-2156",
        "verdict": verdict,
        "pack_sha256": pack_sha,
        "curves_certified": {"c0_c9": 10, "s02699": 20},
        "targets_verified_kP_eq_Q": {"c0_c9": 160, "s02699": 160},
        "rows_verified": {"fresh_m2832": fresh_rows, "reused_s02983": reused_s02983_rows, "reused_s02699_m64_cells": 6},
        "cap_restarts_c0_c9": total_caps_c,
        "calib_gate": calib_gate,
        "per_m": per_m,
        "local_exponents": local_exps,
        "models": models,
        "eg_eff_fits": eg_fits,
        "eg_eff_strictly_monotone": eg_monotone_dif,
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))

if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""
Independent Python 3 stdlib verifier for T-2166:
Is the deterministic end-game excess a universal power law y = b(m) * eg^p
with p ~ 0.6-0.8 across W and J, not linear W * 2^DB?

Recomputes from packed rows:
- Certification of 10 fresh 44-bit j=0 curves (p, r prime, on-curve, [r]P = O, r^2 > 16p)
- Verification of 160 public targets Q and all 5,280 recovered scalars via [k]P == Q
- Calibration gate vs verified S-02722 (m=1,4,16) and S-02699 (m=16,64)
- Per-cell deterministic & random excess y = cost - leading, escapes, cap restarts
- Power-law y = b * eg^p fits on DB in {14, 16, 18}, p_hi, p_20, log-residual curvature,
  10-curve cluster bootstrap 95% CIs, AIC vs linear p=1, out-of-sample DB=20 residuals
- Control invariance across W in {16, 64} and J in {64, 256} (both p_hi and matched eg=1.0)
- b(m) monotonicity / m^q scaling and explicit pre-registered verdict
"""
import base64
import hashlib
import json
import lzma
import math
import random
import time
from pathlib import Path

DATA_PATH = Path(__file__).resolve().parent / "data_t2166.lzma.b85"
C_CONST = math.sqrt(math.pi / 4.0)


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


def ec_add(p: int, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(p: int, k: int, P):
    acc = None
    base = P
    while k > 0:
        if k & 1:
            acc = ec_add(p, acc, base)
        base = ec_add(p, base, base)
        k >>= 1
    return acc


def fit_power_and_lin(egs, ys):
    """Fit y = b * eg^p and y = b_lin * eg in log space on 3 points (DB 14, 16, 18)."""
    lx = [math.log(e) for e in egs]
    ly = [math.log(y) for y in ys]
    n = len(lx)
    mx = sum(lx) / n
    my = sum(ly) / n
    p = sum((a - mx) * (b - my) for a, b in zip(lx, ly)) / sum((a - mx) ** 2 for a in lx)
    b = math.exp(my - p * mx)
    # Linear p=1 in log space: log(y) = log(b_lin) + 1 * log(eg)
    b_lin = math.exp(sum(ly[i] - lx[i] for i in range(n)) / n)
    rss_pow = sum((ly[i] - (math.log(b) + p * lx[i])) ** 2 for i in range(n))
    rss_lin = sum((ly[i] - (math.log(b_lin) + lx[i])) ** 2 for i in range(n))
    ss_tot = sum((ly[i] - my) ** 2 for i in range(n))
    r2_pow = 1.0 - rss_pow / ss_tot if ss_tot > 0 else 1.0
    eps = 1e-18
    aic_pow = n * math.log(max(rss_pow, eps) / n) + 4.0
    aic_lin = n * math.log(max(rss_lin, eps) / n) + 2.0
    curv = ly[2] - 2.0 * ly[1] + ly[0]
    p_hi = (ly[2] - ly[1]) / math.log(4.0)
    return {
        "p": p,
        "b": b,
        "b_lin": b_lin,
        "r2_pow": r2_pow,
        "rss_pow": rss_pow,
        "rss_lin": rss_lin,
        "aic_pow": aic_pow,
        "aic_lin": aic_lin,
        "curv": curv,
        "p_hi": p_hi,
    }


def quantile_ci(vals):
    s = sorted(vals)
    n = len(s)
    return [round(s[int(0.025 * n)], 4), round(s[int(0.975 * n)], 4)]


def main():
    t0 = time.perf_counter()
    raw_bytes = DATA_PATH.read_bytes()
    assert b"\r" not in raw_bytes
    data_sha = hashlib.sha256(raw_bytes).hexdigest()
    ship = json.loads(lzma.decompress(base64.b85decode(raw_bytes.replace(b"\n", b""))).decode("utf-8"))

    curves = ship["curves"]
    targets = ship["targets"]
    assert len(curves) == 10 and len(targets) == 160

    # 1. Independently certify all 10 fresh 44-bit j=0 curves
    seen_p = set()
    inv_sqrtr = []
    for i, cv in enumerate(curves):
        p, b, r, px, py = cv["p"], cv["b"], cv["r"], cv["px"], cv["py"]
        assert cv["idx"] == i and p not in seen_p
        seen_p.add(p)
        c_off = (1 << 44) - p
        assert 1 <= c_off < 4096 and p % 3 == 1 and is_prime(p)
        assert is_prime(r) and r * r > 16 * p
        assert abs(p + 1 - r) <= 2 * math.isqrt(p) + 1
        assert (py * py - px * px * px - b) % p == 0
        assert ec_mul(p, r, (px, py)) is None
        inv_sqrtr.append(1.0 / math.sqrt(r))
    mean_inv_sqrtr = sum(inv_sqrtr) / len(inv_sqrtr)

    # 2. Verify all 160 public targets Q lie on their curves
    target_map = {}
    for t in targets:
        ci, ti = t["curve"], t["target"]
        cv = curves[ci]
        qx, qy = t["qx"], t["qy"]
        assert (qy * qy - qx * qx * qx - cv["b"]) % cv["p"] == 0
        target_map[(ci, ti)] = t
    assert len(target_map) == 160

    # 3. Verify all 33 cells x 160 = 5,280 rows and every recovered scalar [k_rec]P == Q
    cells_by_key = {}
    verified_k = {}
    total_rows = 0
    total_caps = 0
    for cell in ship["cells"]:
        key = (cell["W"], cell["J"], cell["m"], cell["DB"], cell["em"])
        rs = cell["rows"]
        assert len(rs) == 160
        for row in rs:
            ci, ti, adds, esc, cap_r, br, k_rec = row
            cv = curves[ci]
            t = target_map[(ci, ti)]
            assert 1 <= k_rec < cv["r"] and adds > 0
            if (ci, ti) not in verified_k:
                pt = ec_mul(cv["p"], k_rec, (cv["px"], cv["py"]))
                assert pt == (t["qx"], t["qy"]), f"[k]P != Q at {(ci, ti)}"
                verified_k[(ci, ti)] = k_rec
            else:
                assert verified_k[(ci, ti)] == k_rec, f"Inconsistent k_rec at {key} {(ci, ti)}"
            total_rows += 1
            total_caps += cap_r
        cells_by_key[key] = rs
    assert len(cells_by_key) == 33 and total_rows == 5280

    # Helper: per-curve mean normalized cost for a cell
    def curve_costs(key):
        rs = cells_by_key[key]
        out = [0.0] * 10
        cnt = [0] * 10
        for ci, ti, adds, esc, cap_r, br, k_rec in rs:
            out[ci] += adds * inv_sqrtr[ci]
            cnt[ci] += 1
        return [out[c] / cnt[c] for c in range(10)]

    # 4. Calibration gate vs S-02722 (m=1,4,16) and S-02699 (m=16,64)
    c480_means = {}
    for entry in ship["calib480"]:
        m, db = entry["m"], entry["DB"]
        vals = [adds * inv_sqrtr[ci] for ci, adds in entry["rows"]]
        assert len(vals) == 480
        c480_means[(m, db)] = sum(vals) / len(vals)

    ref22 = {(1, 14): 1.0594, (1, 16): 1.4598, (1, 18): 2.1737,
             (4, 14): 2.0348, (4, 16): 2.5632, (4, 18): 3.6701,
             (16, 14): 4.0071, (16, 16): 4.7792, (16, 18): 6.3446}
    ref99 = {(16, 14): 3.861, (16, 16): 4.815, (16, 18): 6.524,
             (64, 14): 7.609, (64, 16): 8.666, (64, 18): 11.682}

    calib_errs_22 = []
    calib_errs_99 = []
    for (m, db), rv in ref22.items():
        ours = sum(curve_costs((64, 256, m, db, 2))) / 10.0 if m in (1, 4) else c480_means[(m, db)]
        calib_errs_22.append(round(100.0 * (ours - rv) / rv, 2))
    for (m, db), rv in ref99.items():
        ours = c480_means[(m, db)]
        calib_errs_99.append(round(100.0 * (ours - rv) / rv, 2))
    calib_gate = {
        "s02722_max_abs_pct": round(max(abs(e) for e in calib_errs_22), 2),
        "s02722_mean_abs_pct": round(sum(abs(e) for e in calib_errs_22) / len(calib_errs_22), 2),
        "s02699_mean_pct": round(sum(calib_errs_99) / len(calib_errs_99), 2),
        "s02699_max_abs_pct": round(max(abs(e) for e in calib_errs_99), 2),
        "pass_s02722_3pct": all(abs(e) <= 3.0 for e in calib_errs_22),
        "pass_s02699_mean_3pct": abs(sum(calib_errs_99) / len(calib_errs_99)) <= 3.0,
    }

    # 5. Primary & m=64 deterministic power-law fits + DB=20 out-of-sample residuals + cluster CIs
    rng = random.Random(2166)
    n_boot = 4000
    boot_samples = [[rng.randrange(10) for _ in range(10)] for _ in range(n_boot)]

    det_series = {}
    for m in (1, 4, 16, 64):
        lead = C_CONST * math.sqrt(m)
        egs = [64 * (1 << db) * mean_inv_sqrtr for db in (14, 16, 18, 20)]
        cc = [curve_costs((64, 256, m, db, 2)) for db in (14, 16, 18, 20)]
        ys = [sum(c) / 10.0 - lead for c in cc]
        fit = fit_power_and_lin(egs[:3], ys[:3])
        y20_pow = fit["b"] * (egs[3] ** fit["p"])
        y20_lin = fit["b_lin"] * egs[3]
        res20_pow = 100.0 * (ys[3] - y20_pow) / y20_pow
        res20_lin = 100.0 * (ys[3] - y20_lin) / y20_lin
        p_20 = math.log(ys[3] / ys[2]) / math.log(4.0)

        b_p, b_b, b_phi, b_p20, b_curv, b_r20 = [], [], [], [], [], []
        for idx_s in boot_samples:
            ys_b = [sum(cc[j][c] for c in idx_s) / 10.0 - lead for j in range(4)]
            if all(v > 1e-6 for v in ys_b):
                fb = fit_power_and_lin(egs[:3], ys_b[:3])
                b_p.append(fb["p"])
                b_b.append(fb["b"])
                b_phi.append(fb["p_hi"])
                b_p20.append(math.log(ys_b[3] / ys_b[2]) / math.log(4.0))
                b_curv.append(fb["curv"])
                yp = fb["b"] * (egs[3] ** fb["p"])
                b_r20.append(100.0 * (ys_b[3] - yp) / yp)

        det_series[f"m{m}"] = {
            "ys": [round(v, 4) for v in ys],
            "p": round(fit["p"], 4),
            "p_ci95": quantile_ci(b_p),
            "b": round(fit["b"], 4),
            "b_ci95": quantile_ci(b_b),
            "p_hi": round(fit["p_hi"], 4),
            "p_hi_ci95": quantile_ci(b_phi),
            "p_20": round(p_20, 4),
            "p_20_ci95": quantile_ci(b_p20),
            "curv": round(fit["curv"], 4),
            "curv_ci95": quantile_ci(b_curv),
            "aic_pow": round(fit["aic_pow"], 2),
            "aic_lin": round(fit["aic_lin"], 2),
            "db20_pow_resid_pct": round(res20_pow, 2),
            "db20_pow_resid_ci95": quantile_ci(b_r20),
            "db20_lin_resid_pct": round(res20_lin, 2),
            "boot_valid": len(b_p),
        }

    # 6. Controls at m=16: W=16,J=256 vs W=64,J=256 vs W=64,J=64
    lead16 = C_CONST * 4.0
    controls = {}
    ctrl_specs = [
        ("W64_J256", 64, 256),
        ("W16_J256", 16, 256),
        ("W64_J64", 64, 64),
    ]
    ctrl_cc = {}
    for name, W, J in ctrl_specs:
        c16 = curve_costs((W, J, 16, 16, 2))
        c18 = curve_costs((W, J, 16, 18, 2))
        ctrl_cc[name] = (c16, c18)
        y16 = sum(c16) / 10.0 - lead16
        y18 = sum(c18) / 10.0 - lead16
        phi = math.log(y18 / y16) / math.log(4.0)
        b_phi = []
        for idx_s in boot_samples:
            y16b = sum(c16[c] for c in idx_s) / 10.0 - lead16
            y18b = sum(c18[c] for c in idx_s) / 10.0 - lead16
            if y16b > 1e-6 and y18b > 1e-6:
                b_phi.append(math.log(y18b / y16b) / math.log(4.0))
        controls[name] = {
            "y16": round(y16, 4),
            "y18": round(y18, 4),
            "p_hi": round(phi, 4),
            "p_hi_ci95": quantile_ci(b_phi),
        }

    # Matched eg=1.0 comparison: W=16,DB=18 vs W=64,DB=16 (both have eg = 1.000)
    c_w64_eg1 = ctrl_cc["W64_J256"][0]
    c_w16_eg1 = ctrl_cc["W16_J256"][1]
    y_w64_eg1 = sum(c_w64_eg1) / 10.0 - lead16
    y_w16_eg1 = sum(c_w16_eg1) / 10.0 - lead16
    b_eg1_rat = []
    for idx_s in boot_samples:
        a = sum(c_w16_eg1[c] for c in idx_s) / 10.0 - lead16
        b = sum(c_w64_eg1[c] for c in idx_s) / 10.0 - lead16
        if a > 1e-6 and b > 1e-6:
            b_eg1_rat.append(a / b)
    matched_eg1 = {
        "y_W64_DB16": round(y_w64_eg1, 4),
        "y_W16_DB18": round(y_w16_eg1, 4),
        "ratio_W16_over_W64": round(y_w16_eg1 / y_w64_eg1, 4),
        "ratio_ci95": quantile_ci(b_eg1_rat),
    }

    # 7. b(m) monotonicity and m^q fit across m in {1, 4, 16, 64}
    bs = [det_series[f"m{m}"]["b"] for m in (1, 4, 16, 64)]
    b_monotone = all(bs[i] < bs[i + 1] for i in range(len(bs) - 1))
    lm = [math.log(m) for m in (1, 4, 16, 64)]
    lb = [math.log(v) for v in bs]
    mlm, mlb = sum(lm) / 4.0, sum(lb) / 4.0
    q_bm = sum((a - mlm) * (b - mlb) for a, b in zip(lm, lb)) / sum((a - mlm) ** 2 for a in lm)

    # 8. Random-escape summary (paired cells)
    rand_summary = {}
    for W, J, m, db in [
        (64, 256, 1, 14), (64, 256, 1, 16), (64, 256, 1, 18),
        (64, 256, 4, 14), (64, 256, 4, 16), (64, 256, 4, 18),
        (64, 256, 16, 14), (64, 256, 16, 16), (64, 256, 16, 18),
        (16, 256, 16, 16), (16, 256, 16, 18),
        (64, 64, 16, 16), (64, 64, 16, 18),
    ]:
        cost = sum(curve_costs((W, J, m, db, 1))) / 10.0
        x = (1 << db) / (2.0 * J)
        lead = C_CONST * math.sqrt(m) * math.sqrt(1.0 + x)
        rand_summary[f"W{W}_J{J}_m{m}_DB{db}"] = {
            "cost": round(cost, 3),
            "y": round(cost - lead, 3),
        }

    # 9. Pre-registered refutation checks
    any_primary_p_ci_has_1 = any(det_series[f"m{m}"]["p_ci95"][1] >= 1.0 for m in (1, 4, 16))
    any_db20_resid_gt_10pct = any(abs(det_series[f"m{m}"]["db20_pow_resid_pct"]) > 10.0 for m in (1, 4, 16))
    all_phi_lt_1 = all(det_series[f"m{m}"]["p_hi_ci95"][1] < 1.0 for m in (1, 4, 16, 64))
    w_ci_disjoint = (
        controls["W16_J256"]["p_hi_ci95"][1] < controls["W64_J256"]["p_hi_ci95"][0]
        or controls["W64_J256"]["p_hi_ci95"][1] < controls["W16_J256"]["p_hi_ci95"][0]
    )
    j_ci_disjoint = (
        controls["W64_J64"]["p_hi_ci95"][1] < controls["W64_J256"]["p_hi_ci95"][0]
        or controls["W64_J256"]["p_hi_ci95"][1] < controls["W64_J64"]["p_hi_ci95"][0]
    )
    refuted = any_primary_p_ci_has_1 or any_db20_resid_gt_10pct or w_ci_disjoint or j_ci_disjoint or (not b_monotone)
    verdict = "refutes" if refuted else "supports"

    elapsed_s = round(time.perf_counter() - t0, 3)
    out = {
        "task": "T-2166",
        "data_sha256": data_sha,
        "curves_certified": 10,
        "targets_verified": 160,
        "rows_verified_kP_eq_Q": total_rows,
        "cap_restarts_total": total_caps,
        "calib_gate": calib_gate,
        "det_series": det_series,
        "controls_m16": controls,
        "matched_eg1_m16": matched_eg1,
        "bm_monotone": b_monotone,
        "bm_q_exponent": round(q_bm, 4),
        "rand_cells_count": len(rand_summary),
        "refutation_flags": {
            "any_primary_p_ci_has_1": any_primary_p_ci_has_1,
            "any_db20_pow_resid_gt_10pct": any_db20_resid_gt_10pct,
            "all_p_hi_ci_lt_1": all_phi_lt_1,
            "w_p_hi_ci_disjoint": w_ci_disjoint,
            "j_p_hi_ci_disjoint": j_ci_disjoint,
            "bm_monotone": b_monotone,
        },
        "verdict": verdict,
        "elapsed_s": elapsed_s,
        "ok": True,
    }
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()

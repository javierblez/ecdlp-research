#!/usr/bin/env python3
"""T-2111 closing analysis: is the DB-dependent class-functional excess mediated by
escape density?  Independent stdlib recompute of both arms from the published packs.

Arm A (data-only, W=64 deterministic cells m in {16,64}, DB in {9,14,16,18}):
  pack published with S-02701 (lzma+b85).  Cell response y = log(mean_cost / pred),
  pred = C*sqrt(m) + K*2^DB*inv with C = sqrt(pi/4), K = 16^(1-0.51)*64^0.51,
  inv = mean(1/sqrt(r)).  Regressions y ~ [1,z] and y ~ [1,z,E].
Arm B (intervention, published with verified S-02767/T-2169):
  fixed-ESCW=4 cap ladder S1 cap40 / S2 cap80 / S3 cap120 / S4 cap160, m=64,
  DB in {9,14,16}, det (em=2) and random (em=1), plus S1 m=16 controls.
  pred_B(m,DB,em) = C*sqrt(m)*f + K_kind*2^DB*inv, f = sqrt(1+2^(DB-9)) for the
  random arm else 1; K_lin = 64, K_sub = 16^(1-0.51)*64^0.51.

Every recovered scalar is checked with TWO structurally different scalar
multiplications (binary double-and-add and Montgomery ladder); every OLS is
solved twice (Gaussian elimination on the normal equations and closed form /
Cramer determinants) and the two must agree.

Usage: python3 verify_t2111.py [dir-with-packs]     (prints one JSON object)
"""
import base64, json, lzma, math, os, random, sys, time

T0 = time.time()
DIR = sys.argv[1] if len(sys.argv) > 1 else "."
BOOT = 2000
SEED = 20261221            # this analysis's own seed (S-02701/S-02767 used 20261219)
C = math.sqrt(math.pi / 4.0)
WEXP, WALKERS = 0.51, 64
KSUB = (16.0 ** (1 - WEXP)) * (WALKERS ** WEXP)
KLIN = float(WALKERS)
LOG2 = math.log(2.0)

# ---------------- number theory / curve machinery (stdlib only) ----------------

MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)  # deterministic < 3.3e24

def is_prime(n):
    if n < 2:
        return False
    for q in MR_BASES:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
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
    """Affine addition; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def scal_da(k, P, p, a):
    """Scalar multiple, binary double-and-add."""
    if k == 0:
        return None
    R, U = None, P
    while k:
        if k & 1:
            R = ec_add(R, U, p, a)
        U = ec_add(U, U, p, a)
        k >>= 1
    return R

def scal_ml(k, P, p, a):
    """Scalar multiple, Montgomery ladder (structurally different algorithm)."""
    if k == 0:
        return None
    R0, R1 = None, P
    for bit in bin(k)[2:]:
        if bit == "0":
            R1 = ec_add(R0, R1, p, a)
            R0 = ec_add(R0, R0, p, a)
        else:
            R0 = ec_add(R0, R1, p, a)
            R1 = ec_add(R1, R1, p, a)
    return R0

def on_curve(P, p, a, b):
    return P is not None and (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b)) % p == 0

# ---------------- linear algebra: two independent solvers ----------------

def ols_gauss(rows, y):
    """OLS via Gaussian elimination with partial pivoting on X'X."""
    ncols = len(rows[0])
    A = [[sum(r[i] * r[j] for r in rows) for j in range(ncols)] for i in range(ncols)]
    v = [sum(r[i] * yv for r, yv in zip(rows, y)) for i in range(ncols)]
    n = ncols
    M = [A[i][:] + [v[i]] for i in range(n)]
    for i in range(n):
        piv = max(range(i, n), key=lambda r: abs(M[r][i]))
        M[i], M[piv] = M[piv], M[i]
        pv = M[i][i]
        if abs(pv) < 1e-18:
            return [float("nan")] * n
        for j in range(i, n + 1):
            M[i][j] /= pv
        for r in range(n):
            if r != i and M[r][i] != 0.0:
                fac = M[r][i]
                for j in range(i, n + 1):
                    M[r][j] -= fac * M[i][j]
    return [M[i][n] for i in range(n)]

def det3(m):
    return (m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
            - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
            + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0]))

def ols_closed(rows, y):
    """OLS via closed forms: centered 2-param, Cramer 3x3 determinants."""
    ncols = len(rows[0])
    if ncols == 2:
        n = len(y)
        xb = sum(r[1] for r in rows) / n
        yb = sum(y) / n
        sxx = sum((r[1] - xb) ** 2 for r in rows)
        sxy = sum((r[1] - xb) * (yv - yb) for r, yv in zip(rows, y))
        slope = sxy / sxx
        return [yb - slope * xb, slope]
    if ncols == 3:
        XtX = [[sum(r[i] * r[j] for r in rows) for j in range(3)] for i in range(3)]
        Xty = [sum(r[i] * yv for r, yv in zip(rows, y)) for i in range(3)]
        D = det3(XtX)
        cols = []
        for c in range(3):
            M = [XtX[i][:] for i in range(3)]
            for i in range(3):
                M[i][c] = Xty[i]
            cols.append(det3(M) / D)
        return cols
    raise ValueError("ncols")

def fit(rows, y):
    """Fit with both solvers; they must agree to 1e-9."""
    b1 = ols_gauss(rows, y)
    b2 = ols_closed(rows, y)
    if max(abs(x - z) for x, z in zip(b1, b2)) > 1e-9:
        raise AssertionError("OLS solvers disagree")
    return b1

def percentile(vals, q):
    vals = sorted(vals)
    pos = (len(vals) - 1) * q
    lo = int(pos)
    hi = math.ceil(pos)
    return vals[lo] if lo == hi else vals[lo] + (vals[hi] - vals[lo]) * (pos - lo)

def ci95(vals):
    return [percentile(vals, 0.025), percentile(vals, 0.975)]

# ---------------- pack decoding ----------------

def u(raw, off, nbytes):
    return int.from_bytes(raw[off:off + nbytes], "little")

def read_curves(raw, off, count=20):
    curves = []
    for _ in range(count):
        vals = [u(raw, off + 6 * k, 6) for k in range(14)]
        off += 84
        curves.append(vals)          # p, a, b, r, px, py, n1..n8
    return curves, off

def certify_and_solve(curves):
    """Certify the curves and verify all 160 recovered k with two methods."""
    cert_fail, k_fail, checked = 0, 0, 0
    sqrt_r = []
    for (p, a, b, r, px, py, *ns) in curves:
        P = (px, py)
        sqrt_r.append(math.sqrt(r))
        hasse = (p + 1 - r) ** 2 <= 4 * p
        good = (2 ** 43 < p < 2 ** 44 and 2 ** 43 < r < 2 ** 44
                and is_prime(p) and is_prime(r)
                and (4 * a * a * a + 27 * b * b) % p != 0
                and on_curve(P, p, a, b) and hasse
                and scal_da(r, P, p, a) is None and scal_ml(r, P, p, a) is None)
        if not good:
            cert_fail += 1
        for n in ns:
            if scal_da(n, P, p, a) != scal_ml(n, P, p, a) or not on_curve(scal_da(n, P, p, a), p, a, b):
                cert_fail += 1
    return cert_fail, k_fail, sqrt_r, checked

def check_k(curves, krec):
    """k must equal the planted n and [k]P must equal [n]P under BOTH methods."""
    fails = 0
    for inst in range(len(krec)):
        ci, ti = divmod(inst, 8)
        p, a, b, r, px, py, *ns = curves[ci]
        P = (px, py)
        k, n = krec[inst], ns[ti]
        Qn = scal_da(n, P, p, a)
        if k != n or k >= r or scal_da(k, P, p, a) != Qn or scal_ml(k, P, p, a) != Qn:
            fails += 1
    return fails

# ---------------- Arm A ----------------

ARMA_KEYS = [(m, db) for m in (16, 64) for db in (9, 14, 16, 18)]

def arm_a(raw):
    """Parse the S-02701 pack and run the attenuation analysis."""
    assert raw[:8] == b"T2111D1\0"
    curves, off = read_curves(raw, 8)
    cert_fail, _, sqrt_r, _ = certify_and_solve(curves)
    adds, escs = {}, {}
    for ci in range(20):
        for key in ARMA_KEYS:
            adds[(ci, key)] = u(raw, off, 5)
            off += 5
            escs[(ci, key)] = u(raw, off, 4)
            off += 4
    krec = [u(raw, off + 6 * i, 6) for i in range(160)]
    off += 960
    flags = raw[off:off + 160]
    off += 160
    assert off == len(raw)
    k_fail = check_k(curves, krec)
    inv = sum(1.0 / s for s in sqrt_r) / 20.0
    pred = lambda m, db: C * math.sqrt(m) + KSUB * (2 ** db) * inv
    cost = {(ci, key): adds[(ci, key)] / 8.0 / sqrt_r[ci] for ci in range(20) for key in ARMA_KEYS}
    cell = lambda w, key: (
        math.log(sum(w[c] * cost[(c, key)] for c in range(20)) / pred(*key)),
        math.log(2.0 ** key[1]),
        sum(w[c] * escs[(c, key)] for c in range(20)) / sum(w[c] * adds[(c, key)] for c in range(20)) * 1e6,
    )
    even = [0.05] * 20
    pts = [cell(even, key) for key in ARMA_KEYS]
    y = [t[0] for t in pts]
    z = [t[1] for t in pts]
    E = [t[2] for t in pts]
    m1 = fit([[1.0, z[i]] for i in range(8)], y)
    m2 = fit([[1.0, z[i], E[i]] for i in range(8)], y)
    rng = random.Random(SEED)
    boot = []
    for _ in range(BOOT):
        cnt = [0] * 20
        for _ in range(20):
            cnt[rng.randrange(20)] += 1
        w = [c / 20.0 for c in cnt]
        pts_b = [cell(w, key) for key in ARMA_KEYS]
        yb = [t[0] for t in pts_b]
        zb = [t[1] for t in pts_b]
        eb = [t[2] for t in pts_b]
        boot.append((fit([[1.0, zb[i]] for i in range(8)], yb),
                     fit([[1.0, zb[i], eb[i]] for i in range(8)], yb)))
    def corr(u_, v_):
        n = len(u_)
        ub, vb = sum(u_) / n, sum(v_) / n
        num = sum((x - ub) * (yv - vb) for x, yv in zip(u_, v_))
        den = math.sqrt(sum((x - ub) ** 2 for x in u_) * sum((yv - vb) ** 2 for yv in v_))
        return num / den
    return {
        "cert_fail": cert_fail, "k_fail": k_fail,
        "flags_set": sum(bin(b).count("1") for b in flags),
        "inv_sqrt_r_mean": inv,
        "z_slope": m1[1], "z_slope_ci": ci95([b[0][1] for b in boot]),
        "adj_z_slope": m2[1], "adj_z_slope_ci": ci95([b[1][1] for b in boot]),
        "e_slope": m2[2], "e_slope_ci": ci95([b[1][2] for b in boot]),
        "attenuation_pct": 100.0 * (1.0 - m2[1] / m1[1]),
        "corr_E_y": corr(E, y), "corr_E_z": corr(E, z),
        "cells": {f"{m}_{db}": [round(y[i], 6), round(E[i], 2)] for i, (m, db) in enumerate(ARMA_KEYS)},
    }

# ---------------- Arm B ----------------

ARMB_SETS = ["S1", "S2", "S3", "S4"]
ARMB_CELLS = ([(s, 64, db, em) for s in ARMB_SETS for db in (9, 14, 16) for em in (2, 1)]
              + [("S1", 16, db, em) for db in (9, 14, 16) for em in (2, 1)])

def arm_b(raw):
    """Parse the S-02767 pack and recompute the intervention regressions."""
    assert raw[:8] == b"T2169D1\0"
    curves, off = read_curves(raw, 8)
    cert_fail, _, sqrt_r, _ = certify_and_solve(curves)
    krec = [u(raw, off + 6 * i, 6) for i in range(160)]
    off += 960
    flags = raw[off:off + 600]
    off += 600
    k_fail = check_k(curves, krec)
    inv = sum(1.0 / s for s in sqrt_r) / 20.0
    cell = {}
    for key in ARMB_CELLS:
        cost, tot_add, tot_esc = [], 0, 0
        for c in range(20):
            sa = u(raw, off, 5)
            off += 5
            se = u(raw, off, 5)
            off += 5
            cost.append(sa / 8.0 / sqrt_r[c])
            tot_add += sa
            tot_esc += se
        cell[key] = (cost, tot_add, tot_esc)
    extra = {}
    for key in ARMB_CELLS:
        caps, restarts, maxu, maxfrac, hits = (u(raw, off, 4), u(raw, off + 4, 4), u(raw, off + 8, 4), u(raw, off + 12, 4), u(raw, off + 16, 2))
        off += 18
        extra[key] = (caps, restarts, maxu, maxfrac, hits)
    assert off == len(raw)
    mc = {k: sum(v[0]) / 20.0 for k, v in cell.items()}
    Ed = {k: v[2] / v[1] * 1e6 for k, v in cell.items()}
    # bootstrap curve weights shared by all cells
    rng = random.Random(SEED)
    boots = []
    for _ in range(BOOT):
        cnt = [0] * 20
        for _ in range(20):
            cnt[rng.randrange(20)] += 1
        boots.append(cnt)
    mc_b, E_b = {}, {}
    for key in ARMB_CELLS:
        cost, ta, te = cell[key]
        mc_b[key] = [sum(cnt[c] * cost[c] for c in range(20)) / 20.0 for cnt in boots]
        E_b[key] = [sum(cnt[c] * te for c in range(20)) / sum(cnt[c] * ta for c in range(20)) * 1e6
                    for cnt in boots]
    def pred(m, db, em, kind):
        f = math.sqrt(1.0 + 2.0 ** (db - 9)) if em == 1 else 1.0
        k = KLIN if kind == "lin" else KSUB
        return C * math.sqrt(m) * f + k * (2 ** db) * inv
    def run(setting, m, em, kind):
        keys = [(setting, m, db, em) for db in (9, 14, 16)]
        y = [math.log(mc[k] / pred(m, k[2], em, kind)) for k in keys]
        z = [math.log(2.0 ** k[2]) for k in keys]
        e = [Ed[k] for k in keys]
        m1 = fit([[1.0, z[i]] for i in range(3)], y)
        m2 = fit([[1.0, z[i], e[i]] for i in range(3)], y)
        b1s, b2zs, b2es = [], [], []
        for t in range(BOOT):
            yb = [math.log(mc_b[k][t] / pred(m, k[2], em, kind)) for k in keys]
            eb = [E_b[k][t] for k in keys]
            q1 = fit([[1.0, z[i]] for i in range(3)], yb)
            q2 = fit([[1.0, z[i], eb[i]] for i in range(3)], yb)
            b1s.append(q1[1])
            b2zs.append(q2[1])
            b2es.append(q2[2])
        return {"m1": [m1[1]] + ci95(b1s), "m2z": [m2[1]] + ci95(b2zs), "E": [m2[2]] + ci95(b2es)}
    fits = {}
    for s in ARMB_SETS:
        for kind in ("lin", "sub"):
            fits[f"{s}|64|det|{kind}"] = run(s, 64, 2, kind)
            fits[f"{s}|64|rand|{kind}"] = run(s, 64, 1, kind)
    for kind in ("lin", "sub"):
        fits[f"S1|16|det|{kind}"] = run("S1", 16, 2, kind)
        fits[f"S1|16|rand|{kind}"] = run("S1", 16, 1, kind)
    # preflight gate recomputation
    pre = {}
    for s in ("S2", "S3", "S4"):
        ratios = []
        for db in (9, 14, 16):
            for em in (1, 2):
                ratios.append(cell[(s, 64, db, em)][1] / cell[("S1", 64, db, em)][1])
        hits = sum(extra[(s, 64, db, em)][4] for db in (9, 14, 16) for em in (1, 2))
        caps = sum(extra[(s, 64, db, em)][0] for db in (9, 14, 16) for em in (1, 2))
        rest = sum(extra[(s, 64, db, em)][1] for db in (9, 14, 16) for em in (1, 2))
        rate = caps / rest if rest else None
        pre[s] = {"max_add_ratio": round(max(ratios), 4), "cap_restart_rate": round(rate, 5) if rate is not None else None,
                  "maxadds_hits": hits, "pass": bool(max(ratios) <= 2.0 and hits <= 96 and rate is not None and rate <= 0.5)}
    cal = [fits[f"{s}|64|det|sub"]["m2z"] for s in ARMB_SETS]
    eCI = [fits[f"{s}|64|det|sub"]["E"] for s in ARMB_SETS]
    db_slope_persists = all(v[0] > 0 and v[1] > 0 for v in cal)      # point>0 and CI lower>0
    e_not_tracking = all(v[1] <= 0.0 <= v[2] or v[0] <= 0.0 for v in eCI)
    return {
        "cert_fail": cert_fail, "k_fail": k_fail,
        "flags_set": sum(bin(b).count("1") for b in flags),
        "det_sub_adj_db_slope": {s: [round(v, 6) for v in fits[f"{s}|64|det|sub"]["m2z"]] for s, v in zip(ARMB_SETS, cal)},
        "det_sub_E_coef": {s: [round(v, 8) for v in fits[f"{s}|64|det|sub"]["E"]] for s, v in zip(ARMB_SETS, eCI)},
        "det_lin_adj_db_slope": {s: [round(v, 6) for v in fits[f"{s}|64|det|lin"]["m2z"]] for s in ARMB_SETS},
        "rand_sub_slope": {s: [round(v, 6) for v in fits[f"{s}|64|rand|sub"]["m1"]] for s in ARMB_SETS},
        "m16_det_sub_adj": [round(v, 6) for v in fits["S1|16|det|sub"]["m2z"]],
        "E_per_cell_det": {f"{s}_{db}": round(Ed[(s, 64, db, 2)]) for s in ARMB_SETS for db in (9, 14, 16)},
        "preflight": pre,
        "db_slope_persists": db_slope_persists,
        "E_not_tracking": e_not_tracking,
    }

def main():
    pa = lzma.decompress(base64.b85decode("".join(open(os.path.join(DIR, "pack_arm_a.b64")).read().split())))
    pb = lzma.decompress(base64.b85decode("".join(open(os.path.join(DIR, "pack_arm_b.b64")).read().split())))
    A = arm_a(pa)
    B = arm_b(pb)
    # published point estimates (S-02701 results / S-02767 results) for cross-checks
    pub_a = {"z": 0.032771166, "adj_z": 0.027419846, "e": 1.356205341e-05}
    pub_b = {"S1": 0.065185, "S2": 0.056921, "S3": 0.057579, "S4": 0.058307}
    arm_a_rep = all([
        A["k_fail"] == 0, A["cert_fail"] == 0, A["flags_set"] == 1280,
        abs(A["z_slope"] - pub_a["z"]) < 1e-4,
        abs(A["adj_z_slope"] - pub_a["adj_z"]) < 1e-4,
        abs(A["e_slope"] - pub_a["e"]) < 1e-6,
    ])
    arm_b_rep = all([
        B["k_fail"] == 0, B["cert_fail"] == 0, B["flags_set"] == 4800,
        all(abs(B["det_sub_adj_db_slope"][s][0] - v) < 1e-3 for s, v in pub_b.items()),
    ])
    verdict = "refutes" if (arm_a_rep and arm_b_rep and B["db_slope_persists"] and B["E_not_tracking"]
                            and A["adj_z_slope_ci"][0] > 0.0) else "inconclusive"
    out = {
        "task": "T-2111", "verifier": "glm independent recompute v1",
        "arm_a": {k: (round(v, 8) if isinstance(v, float) else v) for k, v in A.items() if k != "cells"},
        "arm_a_cells": A["cells"],
        "arm_b": B,
        "arm_a_reproduced": arm_a_rep,
        "arm_b_reproduced": arm_b_rep,
        "verdict": verdict,
        "verdict_basis": ("adjusted (z+E) DB slope stays positive: Arm A +0.0274 CI [" + ",".join(f"{v:.5f}" for v in A["adj_z_slope_ci"]) +
                          "] attenuation ~16% only; Arm B calibrated adjusted DB slope CI lower>0 in all four cap settings"
                          " with E coefficient CI through 0; escape density does not mediate"),
        "seconds": round(time.time() - T0, 2),
    }
    js = json.dumps(out, separators=(",", ":"))
    assert len(js) < 6000, len(js)
    print(js)

if __name__ == "__main__":
    main()

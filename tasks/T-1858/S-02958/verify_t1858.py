#!/usr/bin/env python3
"""Stdlib-only verifier for T-1858: 56-bit j=0 pseudo-Mersenne x-free escape law & Brent trap-rescue ablation."""
import base64
import hashlib
import json
import lzma
import math
from pathlib import Path

EXPECTED_DATA_SHA256 = "6fe5b3174340e8ab3f1fd249f50fe94a7845e7e829f9632ac08753c13806719a"
EXPECTED_FREEZE_SHA256 = "330dc9994e171ef8fe7e51fdc5c3da6743d038735d9713ea9c16c28212097650"
MASK64 = (1 << 64) - 1
W = 64
J = 256


class SplitMix64:
    def __init__(self, seed: int):
        self.s = seed & MASK64

    def next_u64(self) -> int:
        self.s = (self.s + 0x9E3779B97F4A7C15) & MASK64
        z = self.s
        z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
        z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
        return (z ^ (z >> 31)) & MASK64

    def next_mod(self, n: int) -> int:
        lim = MASK64 - (MASK64 % n)
        while True:
            v = self.next_u64()
            if v < lim:
                return v % n

    def randbelow(self, n: int) -> int:
        return self.next_u64() % n


def part_idx(x: int) -> int:
    z = (x * 0x9E3779B97F4A7C15) & MASK64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & MASK64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & MASK64
    return ((z ^ (z >> 31)) & (J - 1))


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d, s = n - 1, 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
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


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k: int, P, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        k >>= 1
    return R


def fold_point(p: int, r: int, y: int, a: int, b: int):
    if y & 1:
        return ((p - y) if y else 0, (r - a) if a else 0, (r - b) if b else 0)
    return (y, a, b)


def verify_reference_trace(curve, target_n: int, seed: int, db: int, em: int, steps: int, expected: dict):
    """Independent pure-Python affine cross-check of the compiled Rust walk engine."""
    p, r = curve["p"], curve["r"]
    P = (curve["Px"], curve["Py"])
    Q = ec_mul(target_n, P, p)
    tab_rng = SplitMix64(seed ^ 0x517CC1B727220A95)
    start_rng = SplitMix64(seed ^ 0xA5A5A5A55A5A5A5A)
    esc_rng = SplitMix64(seed ^ 0x123456789ABCDEF0)

    jumps = []
    for _ in range(J):
        while True:
            a = 1 + tab_rng.next_mod(r - 1)
            b = 1 + tab_rng.next_mod(r - 1)
            pt = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
            if pt is not None:
                jumps.append((pt[0], pt[1], a, b))
                break

    def spawn(rng):
        while True:
            a = 1 + rng.next_mod(r - 1)
            b = 1 + rng.next_mod(r - 1)
            pt = ec_add(ec_mul(a, P, p), ec_mul(b, Q, p), p)
            if pt is not None:
                yf, af, bf = fold_point(p, r, pt[1], a, b)
                return pt[0], yf, af, bf

    wx, wy, wa, wb = [0] * W, [0] * W, [0] * W, [0] * W
    h0, h1, h2, h3 = [-1] * W, [-1] * W, [-1] * W, [-1] * W
    pend_esc = [False] * W
    since_dp = [0] * W
    for w in range(W):
        wx[w], wy[w], wa[w], wb[w] = spawn(start_rng)
        h0[w] = wx[w]

    dp_mask = (1 << db) - 1
    cap_limit = 40 << db
    adds = 0
    dps = 0
    escapes = 0
    lines = []

    while adds < steps:
        nx, ny, na, nb = [0] * W, [0] * W, [0] * W, [0] * W
        for w in range(W):
            base = part_idx(wx[w])
            if pend_esc[w]:
                pend_esc[w] = False
                escapes += 1
                if em == 1:
                    r0 = esc_rng.next_mod(J - 1)
                    k = r0 + 1 if r0 >= base else r0
                else:
                    k = (base + 1) & (J - 1)
            else:
                k = base
            jx, jy, ja, jb = jumps[k]
            pt = ec_add((wx[w], wy[w]), (jx, jy), p)
            if pt is None:
                nx[w] = -1
            else:
                a3 = (wa[w] + ja) % r
                b3 = (wb[w] + jb) % r
                yf, af, bf = fold_point(p, r, pt[1], a3, b3)
                nx[w], ny[w], na[w], nb[w] = pt[0], yf, af, bf

        for w in range(W):
            adds += 1
            xr = nx[w]
            if xr < 0:
                wx[w], wy[w], wa[w], wb[w] = spawn(esc_rng)
                h0[w], h1[w], h2[w], h3[w] = wx[w], -1, -1, -1
                pend_esc[w] = False
                since_dp[w] = 0
                continue
            wx[w], wy[w], wa[w], wb[w] = xr, ny[w], na[w], nb[w]
            since_dp[w] += 1
            if adds <= steps:
                lines.append(f"TRACE\t{adds}\t{w}\t{xr}\t{ny[w]}\t{na[w]}\t{nb[w]}")
            if (xr & dp_mask) == 0:
                dps += 1
                since_dp[w] = 0
            if since_dp[w] >= cap_limit:
                wx[w], wy[w], wa[w], wb[w] = spawn(esc_rng)
                h0[w], h1[w], h2[w], h3[w] = wx[w], -1, -1, -1
                pend_esc[w] = False
                since_dp[w] = 0
                continue
            hit = (xr == h1[w]) or (xr == h2[w]) or (xr == h3[w])
            h3[w], h2[w], h1[w], h0[w] = h2[w], h1[w], h0[w], xr
            if hit:
                pend_esc[w] = True

    digest = hashlib.sha256(("\n".join(lines) + "\n").encode("ascii")).hexdigest()
    assert len(lines) == steps
    assert escapes == expected["escapes"], (escapes, expected["escapes"])
    assert dps == expected["dps"], (dps, expected["dps"])
    assert digest == expected["trace_sha256"], (digest, expected["trace_sha256"])
    assert lines[-1] == expected["last_line"]
    return steps


def f_theta(theta: float) -> float:
    """S-02315 (T-1794) parameter-free min-over-merges integral F(theta)."""
    if theta < 1e-12:
        return 1.0
    umax = max(16.0, 5.0 * ((3.0 * theta) ** (1.0 / 3.0)) + 6.0)
    n = 20000
    h = umax / n
    pi2 = math.pi / 2.0

    def g(u: float) -> float:
        q = u / theta
        ex = (u * u * 0.5 - theta * u + theta * theta) if q > 700.0 else (
            u * u * 0.5 - theta * u + theta * theta * (1.0 - math.exp(-q))
        )
        return math.exp(-pi2 * ex)

    s = g(0.0) + g(umax)
    for i in range(1, n):
        s += (4.0 if (i & 1) else 2.0) * g(i * h)
    return s * h / 3.0


def cboot_mean(curve_means, n_boot=10000, seed=185801):
    k = len(curve_means)
    pt = sum(curve_means) / k
    rng = SplitMix64(seed)
    vals = [sum(curve_means[rng.randbelow(k)] for _ in range(k)) / k for _ in range(n_boot)]
    vals.sort()
    return [round(pt, 5), round(vals[int(0.025 * n_boot)], 5), round(vals[int(0.975 * n_boot)], 5)]


def cboot_ratio(cm_num, cm_den, n_boot=10000, seed=185802):
    k = len(cm_num)
    pt = sum(cm_num) / sum(cm_den)
    rng = SplitMix64(seed)
    vals = []
    for _ in range(n_boot):
        sn = 0.0
        sd = 0.0
        for _ in range(k):
            j = rng.randbelow(k)
            sn += cm_num[j]
            sd += cm_den[j]
        vals.append(sn / sd)
    vals.sort()
    return [round(pt, 5), round(vals[int(0.025 * n_boot)], 5), round(vals[int(0.975 * n_boot)], 5)]


def main():
    base_dir = Path(__file__).resolve().parent
    data_path = base_dir / "data_t1858.lzma.b64"
    raw_bytes = data_path.read_bytes()
    data_sha = hashlib.sha256(raw_bytes).hexdigest()
    assert data_sha == EXPECTED_DATA_SHA256, f"data SHA-256 mismatch: {data_sha}"

    freeze_path = base_dir / "freeze_t1858.json"
    freeze_sha_verified = False
    if freeze_path.exists():
        fsha = hashlib.sha256(freeze_path.read_bytes()).hexdigest()
        assert fsha == EXPECTED_FREEZE_SHA256, f"freeze SHA-256 mismatch: {fsha}"
        freeze_sha_verified = True

    pack = json.loads(lzma.decompress(base64.b64decode(b"".join(raw_bytes.split()))).decode("utf-8"))
    assert pack["freeze_sha256"] == EXPECTED_FREEZE_SHA256
    curves = pack["curves"]
    targets = pack["targets"]
    rows = pack["rows"]

    # 1. Independently certify all 20 56-bit j=0 pseudo-Mersenne curves
    curve_errors = 0
    for idx, c in enumerate(curves):
        p, cc, b, r = c["p"], c["c"], c["b"], c["r"]
        P = (c["Px"], c["Py"])
        beta, lam = c["beta"], c["lam"]
        phiP = ((beta * P[0]) % p, P[1])
        ok = (
            c["idx"] == idx
            and p == (1 << 56) - cc
            and 0 < cc < (1 << 16)
            and p.bit_length() == 56
            and (p % 3 == 1)
            and is_prime(p)
            and is_prime(r)
            and (b % p != 0)
            and (r * r > 16 * p)
            and (abs(p + 1 - r) <= 2 * math.isqrt(p) + 1)
            and ((P[1] * P[1] - (pow(P[0], 3, p) + b)) % p == 0)
            and (ec_mul(r, P, p) is None)
            and (beta != 1 and pow(beta, 3, p) == 1)
            and ((lam * lam + lam + 1) % r == 0)
            and (ec_mul(lam, P, p) == phiP)
        )
        if not ok:
            curve_errors += 1

    # 2. Independently certify all 100 targets Q = [n]P
    target_map = {}
    q_map = {}
    target_errors = 0
    for ci, ti, n_t, seed in targets:
        c = curves[ci]
        P = (c["Px"], c["Py"])
        Q = ec_mul(n_t, P, c["p"])
        if Q is None or ((Q[1] * Q[1] - (pow(Q[0], 3, c["p"]) + c["b"])) % c["p"] != 0):
            target_errors += 1
        target_map[(ci, ti)] = n_t
        q_map[(ci, ti)] = Q

    # 3. Pure-Python affine step-for-step engine cross-check (4,096 steps across em=1 and em=2)
    xcheck_steps = 0
    for em_s, exp in pack["trace_xcheck"].items():
        ci, ti = exp["curve_idx"], exp["target_idx"]
        t_rec = [t for t in targets if t[0] == ci and t[1] == ti][0]
        xcheck_steps += verify_reference_trace(
            curves[ci], t_rec[2], t_rec[3], exp["db"], exp["em"], exp["steps"], exp
        )

    # 4. Independently verify [k_rec]P == Q and k_rec == n on ALL 1,200 rows
    sqrt_r = [math.sqrt(c["r"]) for c in curves]
    mean_inv_sr = sum(1.0 / sr for sr in sqrt_r) / len(sqrt_r)
    c0 = math.sqrt(math.pi / 4.0)
    row_errors = 0
    scalars_verified = 0
    total_adds_all = 0
    cells = {}

    for rec in rows:
        (arm, ci, ti, db, em, adds, dps, entries, udps, esc, caps, degen, krec, solved,
         ptrap, ctrap, dtrap, dpure, dchase, dend, bres, p1, p2, p3, p4, maxp) = rec
        c = curves[ci]
        if (
            solved != 1
            or adds <= 0
            or krec != target_map[(ci, ti)]
            or ec_mul(krec, (c["Px"], c["Py"]), c["p"]) != q_map[(ci, ti)]
        ):
            row_errors += 1
        else:
            scalars_verified += 1
        total_adds_all += adds
        cells.setdefault((arm, db, em), []).append(rec)

    assert curve_errors == 0 and target_errors == 0 and row_errors == 0
    assert len(rows) == 1200 and scalars_verified == 1200 and xcheck_steps == 4096

    # 5. Cell metrics, curve-cluster bootstrap CIs, exact F(theta), and diagnostics
    cell_cm = {}
    cell_summary = {}
    for key in sorted(cells):
        arm, db, em = key
        rs = cells[key]
        assert len(rs) == 100
        by_c = [[] for _ in range(20)]
        for r in rs:
            by_c[r[1]].append(r[5] / sqrt_r[r[1]])
        cm = [sum(v) / 5.0 for v in by_c]
        cell_cm[key] = cm
        seed = 1858000 + arm * 1000 + db * 10 + em
        m_ci = cboot_mean(cm, seed=seed)
        ta = sum(r[5] for r in rs)
        td = sum(r[6] for r in rs)
        te = sum(r[9] for r in rs)
        tc = sum(r[10] for r in rs)
        psi = (1 << db) * mean_inv_sr
        theta = W * psi / c0
        ft = f_theta(theta)
        info = {
            "x": (1 << db) / (2 * J),
            "psi": round(psi, 8),
            "theta": round(theta, 5),
            "F_theta": round(ft, 5),
            "mean_ci": m_ci,
            "adds_per_dp_2db": round((ta / td) / (1 << db), 5),
            "esc_per_1e4": round(te / ta * 1e4, 2),
            "caps": tc,
        }
        if em == 2:
            dpure = sum(r[17] for r in rs)
            dchase = sum(r[18] for r in rs)
            ptrap = sum(r[14] for r in rs)
            ctrap = sum(r[15] for r in rs)
            dend = sum(r[19] for r in rs)
            bres = sum(r[20] for r in rs)
            p_le8 = sum(r[21] for r in rs)
            info["traps"] = ptrap + ctrap
            info["pure_traps"] = ptrap
            info["chase_traps"] = ctrap
            info["traps_per_le8"] = p_le8
            info["dead_adds_pct"] = round((dpure + dchase) / ta * 100.0, 2)
            info["dead_walkers_end_pct"] = round(dend / 64.0, 2)
            info["brent_rescues"] = bres
            info["trap_rate_1e8"] = round((ptrap + ctrap) / (ta - dpure - dchase) * 1e8, 3)
        cell_summary[f"{'base' if arm == 0 else 'brent'}_db{db}_em{em}"] = info

    # 6. Paired ratios (cluster-bootstrap 95% CIs)
    ft10 = f_theta(W * (1 << 10) * mean_inv_sr / c0)
    preds_18_10 = pack["extreme_db_ratio_18_over_10_preds"]

    ratios = {}
    for arm, tag in ((0, "base"), (1, "brent")):
        for db in (18, 20, 22, 24):
            ci = cboot_ratio(cell_cm[(arm, db, 2)], cell_cm[(arm, 10, 2)], seed=1859000 + arm * 100 + db)
            ft_rat = round(f_theta(W * (1 << db) * mean_inv_sr / c0) / ft10, 5)
            ratios[f"{tag}_det_db{db}_over_db10"] = {
                "ratio_ci": ci,
                "pred_F_theta_ratio": ft_rat,
                "inside_F_theta": ci[1] <= ft_rat <= ci[2],
                "pred_sqrt1px_pure": round(math.sqrt((1.0 + (1 << db) / 512.0) / 3.0), 4),
            }

    ratios["base_rand_db18_over_db10"] = {
        "ratio_ci": cboot_ratio(cell_cm[(0, 18, 1)], cell_cm[(0, 10, 1)], seed=1859501),
        "pred_sqrt1px_eg": round(preds_18_10["sqrt_1px_eg"], 5),
    }
    ratios["base_rand_over_det_db10"] = {
        "ratio_ci": cboot_ratio(cell_cm[(0, 10, 1)], cell_cm[(0, 10, 2)], seed=1859502),
        "pred_sqrt1px_eg": round(pack["predictions"]["10"]["paired_ratio_sqrt_eg"], 5),
    }
    ratios["base_rand_over_det_db18"] = {
        "ratio_ci": cboot_ratio(cell_cm[(0, 18, 1)], cell_cm[(0, 18, 2)], seed=1859503),
        "pred_sqrt1px_eg": round(pack["predictions"]["18"]["paired_ratio_sqrt_eg"], 5),
    }
    ratios["brent_over_base_det_db10"] = cboot_ratio(cell_cm[(1, 10, 2)], cell_cm[(0, 10, 2)], seed=1859610)
    ratios["brent_over_base_det_db18"] = cboot_ratio(cell_cm[(1, 18, 2)], cell_cm[(0, 18, 2)], seed=1859618)
    ratios["brent_over_base_det_db24"] = cboot_ratio(cell_cm[(1, 24, 2)], cell_cm[(0, 24, 2)], seed=1859624)

    # 7. DB=18 rand cap-adjusted live cost (subtracting cap_restarts * 40 * 2^18 dead steps)
    r18 = cells[(0, 18, 1)]
    by_c_live = [[] for _ in range(20)]
    for r in r18:
        live_adds = r[5] - r[10] * (40 << 18)
        by_c_live[r[1]].append(live_adds / sqrt_r[r[1]])
    cm_live18 = [sum(v) / 5.0 for v in by_c_live]
    rand18_live_ci = cboot_mean(cm_live18, seed=1859718)
    cap_wasted_r18 = sum(r[10] * (40 << 18) for r in r18)
    tot_adds_r18 = sum(r[5] for r in r18)

    result = {
        "task": "T-1858",
        "data_sha256": data_sha,
        "freeze_sha256": pack["freeze_sha256"],
        "freeze_file_verified": freeze_sha_verified,
        "curves_certified": len(curves),
        "curve_errors": curve_errors,
        "targets_verified": len(targets),
        "target_errors": target_errors,
        "xcheck_steps_exact": xcheck_steps,
        "cells": len(cells),
        "rows": len(rows),
        "scalars_verified": scalars_verified,
        "row_errors": row_errors,
        "total_additions": total_adds_all,
        "pred_18_over_10_xfree_lin": round(preds_18_10["xfree_eg"], 5),
        "pred_18_over_10_xfree_F": round(f_theta(W * (1 << 18) * mean_inv_sr / c0) / ft10, 5),
        "pred_18_over_10_sqrt1px_eg": round(preds_18_10["sqrt_1px_eg"], 5),
        "pred_18_over_10_linear093": round(preds_18_10["linear_093_ratio"], 5),
        "base_det_db18_over_db10": ratios["base_det_db18_over_db10"]["ratio_ci"],
        "brent_det_db18_over_db10": ratios["brent_det_db18_over_db10"]["ratio_ci"],
        "brent_all4_inside_F_theta": all(
            ratios[f"brent_det_db{db}_over_db10"]["inside_F_theta"] for db in (18, 20, 22, 24)
        ),
        "base_all4_exclude_F_theta": all(
            not ratios[f"base_det_db{db}_over_db10"]["inside_F_theta"] for db in (18, 20, 22, 24)
        ),
        "rand18_cap_wasted_pct": round(cap_wasted_r18 / tot_adds_r18 * 100.0, 2),
        "rand18_live_mean_ci": rand18_live_ci,
        "cells_summary": cell_summary,
        "ratios": ratios,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")))


if __name__ == "__main__":
    main()

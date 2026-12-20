#!/usr/bin/env python3
"""Standalone stdlib verifier for T-2390: Certified-curve calibration of weighted
shared-secret multi-group ECDLP recovery.
Independently verifies:
  1. All 4 freshly certified 16-20 bit prime-order elliptic curves (p, r prime, bit bounds,
     non-singular discriminant, Hasse bound, P on curve, r^2 > 16p, [r]P = O).
  2. Explicit planted target verification [n_true % r_i]P_i = Q_i across all 600 unique
     planted target bundles (2,100 explicit EC target points).
  3. Full recovery verification [n_rec % r_i]P_i = Q_i on EVERY group for 100% of recovered
     secrets (and n_rec == n_true), plus 1,800/1,800 exact BSGS/CRT coverage consistency
     and 18 live pure-Python EC BSGS+CRT replays.
  4. Exact theoretical predictions, prediction errors, Wilson 95% CIs, weighted costs per
     trial and per recovery, and paired unweighted-allocation regret with 95% bootstrap CIs.
"""
import base64, hashlib, json, lzma, math, os, random
from fractions import Fraction

def is_prime(n):
    if n < 2: return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x == 1 or x == n - 1: continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1: break
        else: return False
    return True

def ec_add(P, Q, p, a):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)

def ec_mul(k, P, p, a):
    R = None; B = P
    while k:
        if k & 1: R = ec_add(R, B, p, a)
        B = ec_add(B, B, p, a)
        k >>= 1
    return R

def crt_combine(rems, mods):
    R = 0; M = 1
    for rv, mv in zip(rems, mods):
        t = ((rv - R) % mv) * pow(M, -1, mv) % mv
        R += M * t; M *= mv
    return R % M, M

def K_bsgs(r, q):
    m = q // 2; g = q - m
    return min(r, m * g)

def exact_crt_pred(rs_sub, qs, N):
    M = len(rs_sub)
    ps = [Fraction(K_bsgs(r, q), r) for r, q in zip(rs_sub, qs)]
    tot = Fraction(0)
    for mask in range(1 << M):
        pr = 1
        for i in range(M):
            if (mask >> i) & 1: pr *= rs_sub[i]
        if pr >= N:
            term = Fraction(1)
            for i in range(M):
                term *= ps[i] if ((mask >> i) & 1) else (1 - ps[i])
            tot += term
    return tot

def wilson(k, n, z=1.959963984540054):
    phat = float(k) / float(n)
    den = 1.0 + z * z / float(n)
    c = (phat + z * z / (2.0 * n)) / den
    rad = z * math.sqrt((phat * (1.0 - phat) + z * z / (4.0 * n)) / float(n)) / den
    return [round(max(0.0, c - rad), 4), round(min(1.0, c + rad), 4)]

def live_bsgs_one(curve, Q, q):
    m = q // 2; g = q - m
    if m == 0 or g == 0:
        return None, 0
    p, a, r = curve["p"], curve["a"], curve["r"]
    P = tuple(curve["P"])
    tab = {}; X = None
    for j in range(m):
        if X not in tab: tab[X] = j
        X = ec_add(X, P, p, a)
    neg_step = ec_neg(X, p)
    cur = Q
    for k in range(g):
        j = tab.get(cur)
        if j is not None:
            cand = k * m + j
            if cand < r:
                return cand, m + k + 1
        cur = ec_add(cur, neg_step, p, a)
    return None, m + g

def main():
    base = os.path.dirname(os.path.abspath(__file__))
    pack_path = os.path.join(base, "rows_t2390.lzma.b85")
    pack_txt = open(pack_path, "r", encoding="ascii").read()
    pack_sha = hashlib.sha256(pack_txt.encode("ascii")).hexdigest()
    pack = json.loads(lzma.decompress(base64.b85decode("".join(pack_txt.split()))).decode("utf-8"))
    assert pack["format"] == "T2390_PACK_V1"

    curves = pack["curves"]
    cases = pack["cases"]
    strat_names = pack["strat_names"]
    N_TRIALS = pack["n_trials"]
    assert len(curves) == 4 and N_TRIALS >= 50

    # 1. Certify all 4 curves
    for c in curves:
        bits, p, a, b_c, r = c["bits"], c["p"], c["a"], c["b"], c["r"]
        P = tuple(c["P"])
        assert (1 << (bits - 1)) < p < (1 << bits) and (1 << (bits - 1)) < r < (1 << bits)
        assert is_prime(p) and is_prime(r)
        assert (4 * a * a * a + 27 * b_c * b_c) % p != 0
        assert abs(p + 1 - r) <= 2.0 * math.sqrt(p)
        assert (P[1] * P[1] - (P[0] ** 3 + a * P[0] + b_c)) % p == 0
        assert r * r > 16 * p and ec_mul(r, P, p, a) is None

    # 2. Verify all 600 explicit planted target bundles [n_true % r_i]P_i == Q_i
    tg_map = {}
    planted_pts_verified = 0
    for cid, b_idx, tr, n_true, Qs in pack["planted_targets"]:
        case = cases[cid]
        assert 1 <= n_true < case["N"]
        c_idxs = case["c_idxs"]
        assert len(Qs) == len(c_idxs)
        Q_pts = []
        for idx_g, ci in enumerate(c_idxs):
            c = curves[ci]
            Q_exp = ec_mul(n_true % c["r"], tuple(c["P"]), c["p"], c["a"])
            Q_got = None if Qs[idx_g][0] < 0 else (Qs[idx_g][0], Qs[idx_g][1])
            assert Q_exp == Q_got, f"Planted target mismatch cid={cid} b={b_idx} tr={tr} g={idx_g}"
            Q_pts.append(Q_got)
            planted_pts_verified += 1
        tg_map[(cid, b_idx, tr)] = (n_true, Q_pts)

    # 3. Verify all 1,800 trial rows: budget feasibility, exact BSGS+CRT consistency, and [n_rec]P_i == Q_i
    rows_by_key = {}
    rec_verified = 0
    rec_group_checks = 0
    bsgs_exact_ok = 0
    for row in pack["trial_rows"]:
        cid, b_idx, sid, tr, ok, n_rec, q_bud, w_bud, q_act, w_act, n_found, R_S = row
        case = cases[cid]
        c_idxs = case["c_idxs"]
        ws = case["w"]
        b_ent = case["plan"][b_idx]
        qs = b_ent[strat_names[sid]]
        assert q_bud == sum(qs) and w_bud == sum(w * q for w, q in zip(ws, qs)) and w_bud <= b_ent["B"]
        n_true, Q_pts = tg_map[(cid, b_idx, tr)]

        # Exact BSGS coverage consistency
        exp_found = 0; exp_RS = 1
        for ci, q_i in zip(c_idxs, qs):
            r_i = curves[ci]["r"]
            if (n_true % r_i) < K_bsgs(r_i, q_i):
                exp_found += 1
                exp_RS *= r_i
        assert exp_found == n_found and exp_RS == R_S and bool(ok) == (exp_RS >= case["N"])
        bsgs_exact_ok += 1

        if ok:
            assert n_rec == n_true
            for idx_g, ci in enumerate(c_idxs):
                c = curves[ci]
                assert ec_mul(n_rec % c["r"], tuple(c["P"]), c["p"], c["a"]) == Q_pts[idx_g]
                rec_group_checks += 1
            rec_verified += 1
        else:
            assert n_rec == -1
        rows_by_key.setdefault((cid, b_idx, sid), []).append((tr, ok, q_bud, w_bud, q_act, w_act))

    # 4. Live pure-Python EC BSGS+CRT replay on 18 trials (first trial of each strategy for 3 budgets per case)
    live_replays_ok = 0
    for cid in (0, 1):
        case = cases[cid]
        c_idxs = case["c_idxs"]; ws = case["w"]
        for b_idx in (0, 2, 4):
            b_ent = case["plan"][b_idx]
            n_true, Q_pts = tg_map[(cid, b_idx, 0)]
            for sid, sname in enumerate(strat_names):
                qs = b_ent[sname]
                rems = []; mods = []; qa_tot = 0; wa_tot = 0
                for idx_g, (ci, q_i, w_i) in enumerate(zip(c_idxs, qs, ws)):
                    rem, qa = live_bsgs_one(curves[ci], Q_pts[idx_g], q_i)
                    qa_tot += qa; wa_tot += w_i * qa
                    if rem is not None:
                        rems.append(rem); mods.append(curves[ci]["r"])
                RS = 1
                for mv in mods: RS *= mv
                ok_live = 1 if RS >= case["N"] else 0
                n_live = crt_combine(rems, mods)[0] if ok_live else -1
                tr0 = rows_by_key[(cid, b_idx, sid)][0]
                assert tr0[0] == 0 and tr0[1] == ok_live and tr0[4] == qa_tot and tr0[5] == wa_tot
                if ok_live:
                    assert n_live == n_true
                live_replays_ok += 1

    # 5. Aggregate frontier, Wilson 95% CIs, exact pred errors, weighted cost per recovery, and paired regret
    rng = random.Random(20262390)
    summary = {}
    pred_in_ci = 0
    total_pts = 0
    case_b_regret_positive_all = True
    for case in cases:
        cid = case["id"]
        rs_sub = [curves[ci]["r"] for ci in case["c_idxs"]]
        c_out = []
        for b_idx, b_ent in enumerate(case["plan"]):
            B = b_ent["B"]
            pt = {"B": B}
            ok_vecs = {}
            for sid, sname in enumerate(strat_names):
                rows = rows_by_key[(cid, b_idx, sid)]
                qs = b_ent[sname]
                k_ok = sum(r[1] for r in rows)
                n_tr = len(rows)
                rate = float(k_ok) / float(n_tr)
                ci = wilson(k_ok, n_tr)
                pred_f = float(exact_crt_pred(rs_sub, qs, case["N"]))
                err = rate - pred_f
                w_bud = rows[0][3]
                mean_w_act = math.fsum(r[5] for r in rows) / float(n_tr)
                mean_q_act = math.fsum(r[4] for r in rows) / float(n_tr)
                w_per_rec = round(math.fsum(r[5] for r in rows) / float(k_ok), 1) if k_ok > 0 else None
                if ci[0] <= pred_f <= ci[1]:
                    pred_in_ci += 1
                total_pts += 1
                ok_vecs[sname] = [r[1] for r in rows]
                pt[sname] = {
                    "k": k_ok,
                    "r": round(rate, 4),
                    "ci": ci,
                    "p": round(pred_f, 4),
                    "e": round(err, 4),
                    "mw": round(mean_w_act, 1),
                    "wpr": w_per_rec,
                }
            # Paired unweighted-allocation regret: rate(w_opt) - rate(unw_opt) with bootstrap 95% CI
            diffs = [a - b for a, b in zip(ok_vecs["w_opt"], ok_vecs["unw_opt"])]
            reg_pt = math.fsum(diffs) / float(len(diffs))
            bvals = sorted(math.fsum(diffs[rng.randrange(len(diffs))] for _ in range(len(diffs))) / float(len(diffs)) for _ in range(1000))
            pt["reg"] = round(reg_pt, 4)
            pt["reg_ci"] = [round(bvals[25], 4), round(bvals[974], 4)]
            pt["treg"] = round(pt["w_opt"]["p"] - pt["unw_opt"]["p"], 4)
            if cid == 1 and pt["reg_ci"][0] <= 0.0:
                case_b_regret_positive_all = False
            c_out.append(pt)
        summary[case["name"]] = c_out

    out = {
        "ok": True,
        "task": "T-2390",
        "verdict": "completed",
        "pack_sha256": pack_sha,
        "curves_certified": 4,
        "planted_target_points_verified": planted_pts_verified,
        "trials_verified": bsgs_exact_ok,
        "recoveries_verified_kP_eq_Q": rec_verified,
        "recovery_group_checks": rec_group_checks,
        "live_bsgs_crt_replays_ok": live_replays_ok,
        "pred_inside_wilson_ci95": f"{pred_in_ci}/{total_pts}",
        "case_b_regret_ci_positive_all": case_b_regret_positive_all,
        "summary": summary,
    }
    print(json.dumps(out, sort_keys=True, separators=(",", ":")))

if __name__ == "__main__":
    main()

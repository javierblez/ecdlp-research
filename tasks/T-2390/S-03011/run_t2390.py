#!/usr/bin/env python3
"""Producer for T-2390: Certified-curve calibration of weighted shared-secret recovery.
Runs exact full-(x,y) EC BSGS + CRT recovery across 2 pre-registered multi-group cases
(Case A: M=3, N=r0*r1*r2, w=[1,3,6]; Case B: M=4, N=2^48, w=[1,1,6,1]), 5 budgets each,
3 strategies (weighted_opt, unweighted_opt, crt_eq), 60 seed-paired identical targets per
(case, budget) = 1,800 trials total. Ships explicit planted targets Q_i and full per-trial
rows in lossless rows_t2390.lzma.b85.
"""
import base64, hashlib, json, lzma, math, os, random, time

BASE = os.path.dirname(os.path.abspath(__file__))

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
        R += M * t
        M *= mv
    return R % M, M

class BSGSCache:
    """Exact full-(x,y) BSGS cache keyed by (curve_idx, m_baby).
    Covers exact residue interval {0, 1, ..., min(r, m*g) - 1} with zero x-fold ambiguity."""
    def __init__(self, curves):
        self.curves = curves
        self.cache = {}

    def get_table(self, ci, m):
        key = (ci, m)
        if key not in self.cache:
            c = self.curves[ci]
            p, a = c["p"], c["a"]
            P = tuple(c["P"])
            tab = {}
            X = None
            for j in range(m):
                if X not in tab:
                    tab[X] = j
                X = ec_add(X, P, p, a)
            neg_step = ec_neg(X, p)  # -[m]P
            self.cache[key] = (tab, neg_step)
        return self.cache[key]

    def solve(self, ci, Q, q):
        """Returns (residue_or_None, actual_queries_used) for full-(x,y) BSGS with budget q."""
        m = q // 2
        g = q - m
        if m == 0 or g == 0:
            return None, 0
        c = self.curves[ci]
        p, a, r = c["p"], c["a"], c["r"]
        tab, neg_step = self.get_table(ci, m)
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
    t0 = time.time()
    frz = json.loads(open(os.path.join(BASE, "freeze_t2390.json")).read())
    curves = frz["curves"]
    bsgs = BSGSCache(curves)

    cases = [
        {"id": 0, "name": "A_M3_Nprod", "c_idxs": [0, 1, 2], "w": frz["wA"], "N": frz["NA"], "plan": frz["plan_A"]},
        {"id": 1, "name": "B_M4_N2p48", "c_idxs": [0, 1, 2, 3], "w": frz["wB"], "N": frz["NB"], "plan": frz["plan_B"]},
    ]
    strat_names = ["w_opt", "unw_opt", "crt_eq"]
    N_TRIALS = 60
    rng = random.Random(20262390)

    planted_targets = []  # [case_id, b_idx, trial, n_true, [[qx, qy], ...]]
    trial_rows = []       # [case_id, b_idx, strat_id, trial, ok, n_rec, q_bud, w_bud, q_act, w_act, n_found, R_S]

    for case in cases:
        cid = case["id"]
        c_idxs = case["c_idxs"]
        ws = case["w"]
        N_bound = case["N"]
        for b_idx, b_ent in enumerate(case["plan"]):
            B = b_ent["B"]
            # Generate 60 identical paired secrets & explicit EC target points Q_i = [n]P_i
            targets_here = []
            for tr in range(N_TRIALS):
                n_true = rng.randrange(1, N_bound)
                Qs = []
                for ci in c_idxs:
                    c = curves[ci]
                    Q = ec_mul(n_true % c["r"], tuple(c["P"]), c["p"], c["a"])
                    Qs.append([-1, -1] if Q is None else [Q[0], Q[1]])
                planted_targets.append([cid, b_idx, tr, n_true, Qs])
                targets_here.append((tr, n_true, [None if q[0] < 0 else (q[0], q[1]) for q in Qs]))

            for sid, sname in enumerate(strat_names):
                qs = b_ent[sname]
                q_bud = sum(qs)
                w_bud = sum(w * q for w, q in zip(ws, qs))
                assert w_bud <= B, f"Budget violated: {w_bud} > {B}"
                succ_cnt = 0
                tot_w_act = 0
                for tr, n_true, Q_pts in targets_here:
                    rems = []; mods = []
                    q_act = 0; w_act = 0
                    for idx_g, (ci, q_i, w_i) in enumerate(zip(c_idxs, qs, ws)):
                        rem, qa = bsgs.solve(ci, Q_pts[idx_g], q_i)
                        q_act += qa
                        w_act += w_i * qa
                        if rem is not None:
                            rems.append(rem)
                            mods.append(curves[ci]["r"])
                    R_S = 1
                    for mv in mods: R_S *= mv
                    if R_S >= N_bound:
                        n_rec, _ = crt_combine(rems, mods)
                        # Verify [n_rec]P_i == Q_i on EVERY group
                        ok_all = (n_rec == n_true)
                        for idx_g, ci in enumerate(c_idxs):
                            c = curves[ci]
                            if ec_mul(n_rec % c["r"], tuple(c["P"]), c["p"], c["a"]) != Q_pts[idx_g]:
                                ok_all = False
                        assert ok_all, f"CRT verification failed: n_rec={n_rec} n_true={n_true}"
                        ok = 1
                        succ_cnt += 1
                    else:
                        n_rec = -1
                        ok = 0
                    tot_w_act += w_act
                    trial_rows.append([cid, b_idx, sid, tr, ok, n_rec, q_bud, w_bud, q_act, w_act, len(mods), R_S])
                print(f"  {case['name']} B={B:4d} {sname:7s} q={qs}: succ={succ_cnt:2d}/{N_TRIALS} ({succ_cnt/N_TRIALS:.3f}) w_bud={w_bud:4d} mean_w_act={tot_w_act/N_TRIALS:6.1f}")

    pack = {
        "format": "T2390_PACK_V1",
        "curves": curves,
        "cases": cases,
        "strat_names": strat_names,
        "n_trials": N_TRIALS,
        "planted_targets": planted_targets,
        "trial_rows": trial_rows,
    }
    raw = json.dumps(pack, separators=(",", ":")).encode("utf-8")
    comp = lzma.compress(raw, preset=9)
    b85 = base64.b85encode(comp).decode("ascii")
    wrapped = "\n".join(b85[i:i+100] for i in range(0, len(b85), 100)) + "\n"
    out_path = os.path.join(BASE, "rows_t2390.lzma.b85")
    open(out_path, "w", encoding="ascii").write(wrapped)
    print(f"Wrote {out_path} ({len(wrapped)} bytes, {len(planted_targets)} planted targets, {len(trial_rows)} trials) in {time.time()-t0:.2f}s")

if __name__ == "__main__":
    main()

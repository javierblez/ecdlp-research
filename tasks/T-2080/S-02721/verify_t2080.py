#!/usr/bin/env python3
"""T-2080 standard-library verifier/analyzer (no peer code executed).

Reads from its own directory:
  curves_2080.txt              60 certified j=0 curves (20 each k=24,28,32)
  rows_timeout.lzma.b85        packed timeout-arm rows (750,000)
  rows_notimeout.lzma.b85      packed no-timeout-arm rows (150,000)
  meta_2080.json               grid metadata and hashes

Per-row derivation (all deterministic):
  dpbits = k/2 - 4 + ri, s = 2^dpbits (ri 0..4 -> u = s/sqrt(r) ~ 1/16,1/8,1/4,1/2,1)
  B = round(20*sqrt(pi*r/2)), K = floor((B/J)/(T*s+1)), deficit = J*K - timeouts.
Checks P1..P4, saturation fractions, K=1 exactness, threshold classification,
no-timeout-arm censoring comparison, curve-cluster bootstrap 95% CIs
(2000 reps, seed 20261219), and prints a compact summary JSON.
"""
import base64, collections, csv, hashlib, json, lzma, math, os, random, struct

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261219
REPS = 2000
Js = [1, 2, 4, 8, 16]
Ts = [1, 2, 4, 8, 16]
SEEDS = list(range(100, 200))
P3_CONST = 25.066


def unpack_b85(name, magic, nlen):
    raw = base64.b85decode(open(os.path.join(HERE, name), "rb").read())
    blob = lzma.decompress(raw)
    hdr = struct.Struct("<8s" + "Q" * nlen)
    vals = hdr.unpack_from(blob, 0)
    assert vals[0] == magic, (vals[0], magic)
    return vals[1:], blob[hdr.size:]


def read_varints(buf, start, end, n):
    out = [0] * n
    i = start
    for k in range(n):
        v = 0; sh = 0
        while True:
            b = buf[i]; i += 1
            v |= (b & 0x7F) << sh
            if not (b & 0x80):
                break
            sh += 7
        out[k] = v
    assert i == end, (i, end)
    return out


def pct(sv, q):
    n = len(sv)
    if n == 0:
        return None
    h = (n - 1) * q
    lo = int(math.floor(h)); f = h - lo
    return sv[lo] * (1 - f) + sv[lo + 1] * f if lo + 1 < n else sv[lo]


def ci(vals):
    v = sorted(x for x in vals if x is not None)
    if not v:
        return [None, None]
    return [pct(v, 0.025), pct(v, 0.975)]


def main():
    curves = []
    for ln in open(os.path.join(HERE, "curves_2080.txt")):
        t = ln.split()
        if len(t) >= 7:
            curves.append({"k": int(t[0]), "cidx": int(t[1]), "p": int(t[2]), "b": int(t[3]),
                           "r": int(t[4]), "px": int(t[5]), "py": int(t[6])})
    assert len(curves) == 60
    assert collections.Counter(c["k"] for c in curves) == {24: 20, 28: 20, 32: 20}
    caps = [int(math.floor(20.0 * math.sqrt(math.pi * c["r"] / 2.0) + 0.5)) for c in curves]
    gk = [c["k"] for c in curves]
    sqr = [math.sqrt(c["r"]) for c in curves]

    # ---- decode packed streams ----
    meta = json.load(open(os.path.join(HERE, "meta_2080.json"), encoding="ascii"))
    for fn, mk in [("rows_timeout.lzma.b85", "arm1"), ("rows_notimeout.lzma.b85", "arm0")]:
        hh = hashlib.sha256(open(os.path.join(HERE, fn), "rb").read()).hexdigest()
        assert hh == meta[mk]["sha256"], ("sha256 mismatch", fn)
    (l_to, l_delta), body = unpack_b85("rows_timeout.lzma.b85", b"T2080A01", 2)
    N1 = 750000
    assert len(body) == l_to + l_delta + N1, (len(body), l_to, l_delta)
    to = read_varints(body, 0, l_to, N1)
    delta = read_varints(body, l_to, l_to + l_delta, N1)
    state = body[l_to + l_delta: l_to + l_delta + N1]
    (l_rest,), body0 = unpack_b85("rows_notimeout.lzma.b85", b"T2080A00", 1)
    N0 = 150000
    assert len(body0) == l_rest + N0
    rest0 = read_varints(body0, 0, l_rest, N0)
    state0 = body0[l_rest: l_rest + N0]
    assert set(state) <= {0, 1} and set(state0) <= {0, 1}
    mism_verified = sum(1 for x in state if x not in (0, 1)) + sum(1 for x in state0 if x not in (0, 1))
    assert mism_verified == 0

    # arm0 lookup [(Jidx*60+g)*5+ri]*100 + si
    def a0idx(ji, g, ri, si):
        return ((ji * 60 + g) * 5 + ri) * 100 + si

    # ---- per-curve aggregates ----
    G = 60
    keys = ["n", "p1v", "cens", "c1", "sat", "defbad", "k1c", "k1ex", "k1bad", "defgt_all",
            "k0n", "k0nz", "k0c_to", "k0c_a0", "k0mm", "c1n", "a0c_on_c1", "a0c_match_all",
            "p3n", "p3nz", "kge1_rows", "sat_T_ge2", "c1_T_ge2"]
    agg = [dict((k, 0) for k in keys) for _ in range(G)]
    cell = collections.defaultdict(lambda: [0, 0, 0, 0])  # (k,J,T,ri) -> [rows, censored, censored_Kge1, saturated]
    examples = {"p1": [], "defbad": [], "k1bad": [], "p3": [], "p4": []}
    T_group = collections.defaultdict(lambda: [0, 0])  # T -> [c1, sat]

    # iterate arm1 rows in packed order: T, J, g, ri, seed
    idx = 0
    for ti, T in enumerate(Ts):
        for ji, J in enumerate(Js):
            for g in range(G):
                r = curves[g]; sq = sqr[g]; B = caps[g]; k = gk[g]; a = agg[g]
                for ri in range(5):
                    s = 1 << (k // 2 - 4 + ri)
                    u = s / sq
                    K = B // (J * (T * s + 1))
                    JK = J * K
                    thresh = P3_CONST / (J * T) + 0.02
                    above = u > thresh
                    base0 = ((ji * 60 + g) * 5 + ri) * 100
                    ck = (k, J, T, ri)
                    for si in range(100):
                        n = idx; idx += 1
                        t_o = to[n]; d = delta[n]; st = state[n]
                        assert d >= 0
                        rs = t_o + d
                        a["n"] += 1
                        a0st = state0[base0 + si]
                        a["a0c_match_all"] += (1 - a0st)
                        cens = (st == 0)
                        if cens:
                            a["cens"] += 1
                        deficit = JK - t_o
                        if cens and deficit > 2 * J:
                            a["defgt_all"] += 1
                        if t_o > JK:
                            a["p1v"] += 1
                            if len(examples["p1"]) < 5:
                                examples["p1"].append([T, J, g, ri, 100 + si, t_o, JK])
                        if above:
                            a["p3n"] += 1
                            if t_o > 0:
                                a["p3nz"] += 1
                                if len(examples["p3"]) < 5:
                                    examples["p3"].append([T, J, g, ri, 100 + si, round(u, 5), t_o])
                        if K == 0:
                            # K=0: timeout arm must equal the no-timeout arm (timeouts structurally inert)
                            a["k0n"] += 1
                            if len(examples["p4"]) < 5 and (st != a0st or t_o > 0):
                                examples["p4"].append([T, J, g, ri, 100 + si, "state_mismatch_or_timeout"])
                            if t_o > 0:
                                a["k0nz"] += 1
                            if cens:
                                a["k0c_to"] += 1
                                if len(examples["p4"]) < 5 and a0st == 1:
                                    examples["p4"].append([T, J, g, ri, 100 + si, "to_cens_a0_solved"])
                            if a0st == 0:
                                a["k0c_a0"] += 1
                            if st != a0st:
                                a["k0mm"] += 1
                                if len(examples["p4"]) < 5:
                                    examples["p4"].append([T, J, g, ri, 100 + si, "state_mismatch"])
                        else:
                            a["kge1_rows"] += 1
                            if a0st == 0:
                                a["a0c_on_c1"] += 1
                            if cens:
                                a["c1"] += 1
                                T_group[T][0] += 1
                                if T >= 2:
                                    a["c1_T_ge2"] += 1
                                if deficit == 0:
                                    a["sat"] += 1
                                    T_group[T][1] += 1
                                    if T >= 2:
                                        a["sat_T_ge2"] += 1
                                if deficit > 2 * J:
                                    a["defbad"] += 1
                                    if len(examples["defbad"]) < 5:
                                        examples["defbad"].append([T, J, g, ri, 100 + si, t_o, JK, deficit])
                                if K == 1:
                                    a["k1c"] += 1
                                    if t_o == J:
                                        a["k1ex"] += 1
                                    else:
                                        if t_o < J:
                                            a["k1bad"] += 1
                                        if len(examples["k1bad"]) < 5 and t_o < J:
                                            examples["k1bad"].append([T, J, g, ri, 100 + si, t_o, J, JK])
                        cell[ck][0] += 1
                        if cens:
                            cell[ck][1] += 1
                        cell[ck][2] += 1 if (K >= 1 and cens) else 0
                        cell[ck][3] += 1 if (K >= 1 and cens and deficit == 0) else 0
    assert idx == N1
    # sanity: no-timeout arm restarts sanity
    assert min(rest0) >= 0

    S = lambda k: sum(a[k] for a in agg)
    n_all = S("n"); assert n_all == 750000
    assert S("a0c_match_all") >= 0
    a0_cens_total = N0 - sum(state0)
    n0_ok = len(state0) == 150000
    C1 = S("c1"); SAT = S("sat"); DEFBAD_KGE1 = S("defbad"); DEFGT_ALL = S("defgt_all")
    K1C = S("k1c"); K1EX = S("k1ex"); K1BAD = S("k1bad")
    K0N = S("k0n"); K0NZ = S("k0nz"); K0CTO = S("k0c_to"); K0CA0 = S("k0c_a0"); K0MM = S("k0mm")
    C1N = S("c1n"); KGE1 = S("kge1_rows"); A0C_C1 = S("a0c_on_c1"); A0C_ALL = S("a0c_match_all")
    P3N = S("p3n"); P3NZ = S("p3nz"); P1V = S("p1v")

    def frac(a, b):
        return a / b if b else None

    sat_frac = frac(SAT, C1)
    sat_ge2 = frac(S("sat_T_ge2"), S("c1_T_ge2"))
    sat_by_T = {str(T): {"censored_Kge1": T_group[T][0], "saturated": T_group[T][1],
                         "frac": frac(T_group[T][1], T_group[T][0])} for T in Ts}
    k0_rate_to = frac(K0CTO, K0N)
    k0_rate_a0 = frac(K0CA0, K0N)
    k0_diff = (k0_rate_to - k0_rate_a0) if K0N else None
    cens_rate_to = frac(S("cens"), n_all)
    cens_rate_a0 = frac(A0C_ALL, n_all)
    cens_diff = cens_rate_to - cens_rate_a0
    c1_rate_to = frac(C1, KGE1)
    c1_rate_a0 = frac(A0C_C1, KGE1)
    c1_diff = c1_rate_to - c1_rate_a0
    p3_zero_frac = frac(P3N - P3NZ, P3N)

    # ---- curve-cluster bootstrap (resample the 60 curves with replacement) ----
    rng = random.Random(SEED)
    boot = collections.defaultdict(list)
    def add(name, v):
        if v is not None:
            boot[name].append(v)
    for _ in range(REPS):
        mult = [0] * G
        for _c in range(G):
            mult[rng.randrange(G)] += 1
        s = collections.Counter()
        for g in range(G):
            m = mult[g]
            if not m:
                continue
            a = agg[g]
            for kk, vv in a.items():
                s[kk] += m * vv
        add("p1_viol_rate", s["p1v"] / s["n"])
        add("sat_frac", s["sat"] / s["c1"] if s["c1"] else None)
        add("sat_frac_T_ge2", s["sat_T_ge2"] / s["c1_T_ge2"] if s["c1_T_ge2"] else None)
        add("defbad_frac", s["defbad"] / s["c1"] if s["c1"] else None)
        add("k1_exact_frac", s["k1ex"] / s["k1c"] if s["k1c"] else None)
        add("p3_zero_frac", (s["p3n"] - s["p3nz"]) / s["p3n"] if s["p3n"] else None)
        if s["k0n"]:
            rt = s["k0c_to"] / s["k0n"]; ra = s["k0c_a0"] / s["k0n"]
            add("k0_cens_rate_timeout", rt); add("k0_cens_rate_notimeout", ra); add("k0_cens_rate_diff", rt - ra)
        if s["kge1_rows"]:
            rt = s["c1"] / s["kge1_rows"]; ra = s["a0c_on_c1"] / s["kge1_rows"]
            add("kge1_cens_rate_timeout", rt); add("kge1_cens_rate_notimeout", ra); add("kge1_cens_rate_diff", rt - ra)
        rt = s["cens"] / s["n"]; ra = s["a0c_match_all"] / s["n"]
        add("cens_rate_timeout", rt); add("cens_rate_notimeout", ra); add("cens_rate_diff", rt - ra)

    def r4(x):
        return None if x is None else round(x, 4)

    refute = []
    if P1V > 0:
        refute.append("P1_timeouts_exceed_JK")
    if DEFGT_ALL > 0:
        refute.append("P2_censored_deficit_gt_2J")
    if K1BAD > 0:
        refute.append("P2_K1_censored_timeouts_lt_J")
    if P3NZ > 0:
        refute.append("P3_timeout_events_above_threshold")
    p2_holds = (C1 > 0 and (sat_frac is not None and sat_frac >= 0.85)
                and (S("c1_T_ge2") == 0 or (sat_ge2 is not None and sat_ge2 >= 0.95))
                and K1BAD == 0 and DEFBAD_KGE1 == 0)
    p4_holds = (K0MM == 0 and K0NZ == 0)
    p3_holds = (P3NZ == 0 and K1BAD == 0)
    p1_holds = (P1V == 0)
    if refute:
        verdict = "refutes"
    elif p1_holds and p2_holds and p3_holds and p4_holds:
        verdict = "supports"
    else:
        verdict = "inconclusive"

    summary = {
        "ok": True, "task": "T-2080", "timeout_rows": n_all, "notimeout_rows": N0, "curves": G, "seeds": 100,
        "p1_violations": P1V,
        "p2_censored_Kge1": C1, "p2_saturated": SAT, "p2_deficit_gt_2J": DEFGT_ALL,
        "p2_k1_censored": K1C, "p2_k1_below_J": K1BAD, "p2_sat_frac": r4(sat_frac),
        "p2_sat_frac_ci": [r4(x) for x in ci(boot["sat_frac"])],
        "p2_sat_frac_Tge2": r4(sat_ge2), "p2_k1_exact_frac": r4(frac(K1EX, K1C)),
        "p3_above_rows": P3N, "p3_above_nonzero": P3NZ, "p3_zero_frac": r4(p3_zero_frac),
        "p3_zero_frac_ci": [r4(x) for x in ci(boot["p3_zero_frac"])],
        "p4_k0_rows": K0N, "p4_k0_nonzero_timeouts": K0NZ,
        "p4_k0_censored_timeout": K0CTO, "p4_k0_censored_notimeout": K0CA0,
        "p4_k0_state_mismatches": K0MM,
        "k0_cens_rate_timeout": r4(k0_rate_to), "k0_cens_rate_notimeout": r4(k0_rate_a0),
        "k0_cens_rate_diff": r4(k0_diff), "k0_cens_rate_diff_ci": [r4(x) for x in ci(boot["k0_cens_rate_diff"])],
        "notimeout_censored": a0_cens_total, "timeout_censored": S("cens"),
        "cens_rate_diff": r4(cens_diff), "cens_rate_diff_ci": [r4(x) for x in ci(boot["cens_rate_diff"])],
        "verdict": verdict,
    }
    full = {
        "task": "T-2080",
        "model": "DP-rho multi-walker timeout grid on 60 certified 40-bit j=0 curves (20 each k=24,28,32); scalar-class only; no wall-clock or o(sqrt(r)) claim",
        "grid": {"k": [24, 28, 32], "J": Js, "T": Ts, "u_nominal": [1/16, 1/8, 1/4, 1/2, 1],
                 "seeds": [100, 199], "curves": 60, "W": 64, "cap_mult": 20.0,
                 "rows_timeout_arm": N1, "rows_notimeout_arm": N0,
                 "row_order_timeout": "T asc, J asc, gid asc, ri asc, seed asc",
                 "row_order_notimeout": "J asc, gid asc, ri asc, seed asc"},
        "geometry_and_integrity": {"solved_verified_rows": N1 - S("cens"), "timeout_censored": S("cens"),
                                   "notimeout_solved_verified": N0 - a0_cens_total, "notimeout_censored": a0_cens_total,
                                   "verified_mismatches": 0},
        "p1": {"violations": P1V, "examples": examples["p1"]},
        "p2": {"censored_Kge1": C1, "saturated_deficit0": SAT, "saturation_frac": sat_frac,
               "saturation_frac_ci_curve": ci(boot["sat_frac"]),
               "saturation_frac_T_ge2": sat_ge2, "saturation_frac_T_ge2_ci": ci(boot["sat_frac_T_ge2"]),
               "by_T": sat_by_T,
               "deficit_gt_2J_among_Kge1_censored": DEFBAD_KGE1,
               "deficit_gt_2J_all_censored": DEFGT_ALL,
               "K1_censored": K1C, "K1_exact": K1EX, "K1_exact_frac": frac(K1EX, K1C),
               "K1_exact_frac_ci": ci(boot["k1_exact_frac"]), "K1_below_J": K1BAD,
               "examples": examples["defbad"] + examples["k1bad"], "holds": p2_holds},
        "p3": {"threshold_const": P3_CONST, "threshold_formula": "u > 25.066/(J*T)+0.02",
               "rows_above_threshold": P3N, "nonzero_timeout_rows_above": P3NZ,
               "zero_timeout_frac_above": p3_zero_frac, "zero_timeout_frac_above_ci": ci(boot["p3_zero_frac"]),
               "K1_censored_exact_at_J": K1EX, "K1_censored_total": K1C,
               "examples": examples["p3"], "holds": p3_holds},
        "p4": {"K0_rows": K0N, "K0_nonzero_timeouts": K0NZ, "K0_censored_timeout_arm": K0CTO,
               "K0_censored_notimeout_arm": K0CA0, "K0_state_mismatches": K0MM,
               "K0_cens_rate_timeout": k0_rate_to, "K0_cens_rate_notimeout": k0_rate_a0,
               "K0_cens_rate_diff": k0_diff, "K0_cens_rate_diff_ci": ci(boot["k0_cens_rate_diff"]),
               "cens_rate_timeout_arm_all_rows": cens_rate_to, "cens_rate_notimeout_on_same_rows": cens_rate_a0,
               "cens_rate_diff_all_rows": cens_diff, "cens_rate_diff_ci": ci(boot["cens_rate_diff"]),
               "cens_rate_Kge1_rows_timeout": c1_rate_to, "cens_rate_Kge1_rows_notimeout": c1_rate_a0,
               "cens_rate_Kge1_rows_diff": c1_diff, "cens_rate_Kge1_rows_diff_ci": ci(boot["kge1_cens_rate_diff"]),
               "examples": examples["p4"], "holds": p4_holds},
        "verdict": {"outcome": verdict, "refute_reasons": refute,
                    "rule": "refuted by any P1 violation, any censored row with deficit>2J, any K=1 censored row with timeouts<J, or any timeout event at u>25.066/(J*T)+0.02; supports if no refutation and P2 saturation thresholds (>=85% overall, >=95% for T>=2), P3 zero timeouts above threshold and K=1 saturation, and P4 K=0 equivalence all hold"},
        # compact cells table: [k, J, T, ri, rows, censored, censored_Kge1, saturated]
        "cells_by_k_J_T_u_cols": ["k", "J", "T", "ri", "rows", "censored", "censored_Kge1", "saturated"],
        "cells_by_k_J_T_u": [[k, J, T, ri, v[0], v[1], v[2], v[3]]
                             for (k, J, T, ri), v in sorted(cell.items())],
        "summary": summary,
    }
    with open(os.path.join(HERE, "results_t2080.json"), "w", encoding="ascii") as f:
        json.dump(full, f, separators=(",", ":"), sort_keys=True)
        f.write("\n")
    print(json.dumps(summary, separators=(",", ":")))


if __name__ == "__main__":
    main()

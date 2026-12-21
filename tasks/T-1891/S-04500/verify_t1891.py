#!/usr/bin/env python3
"""T-1891 verifier (pure stdlib): rebuild the energy cost model from the published raw data.

Inputs (same directory): raw_unlocked.jsonl and raw_locked.jsonl (every RAPL reading and every
timing line of the measurement), params.json, trace.txt with trace.txt.runs.json (walk trace
of the binaries), environment.txt. The verifier
  1. replays the walk in Python and checks all traced points,
  2. re-derives the moduli, the cube root of unity and the curve points,
  3. recomputes ns/step and J/step per cell from the raw readings,
  4. tests hypotheses (a) and (b) of the task at three bit sizes.
Energy attribution: the RAPL "core" domain of the die holding the pinned CPU, minus a robust
idle power (median of all idle windows of the same mode). A per-cell local baseline (the idle
window before each run) is reported as a sensitivity.
"""
import hashlib
import json
import random
import statistics as st
import sys

W, J = 64, 16
MASK = (1 << 64) - 1
KS = (32, 44, 52)
BACKENDS = ("pm", "montgomery", "barrett")
TDP_PACKAGE_W = 170.0        # AMD EPYC 7351P
THREADS = 32
MR = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    if n < 2:
        return False
    for p in MR:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR:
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


def ec_add(p, A, B):
    if A is None:
        return B
    if B is None:
        return A
    x1, y1 = A
    x2, y2 = B
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    lam = ((3 * x1 * x1) * pow(2 * y1, -1, p) if A == B else (y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(p, k, A):
    R, Q = None, A
    while k:
        if k & 1:
            R = ec_add(p, R, Q)
        Q = ec_add(p, Q, Q)
        k >>= 1
    return R


def on_curve(p, b, Q):
    return Q is not None and (Q[1] * Q[1] - (Q[0] ** 3 + b)) % p == 0


def check_params(params):
    n_pts = 0
    for e in params:
        for name in ("pm", "gen"):
            m = e[name]
            p, w = m["p"], m["omega"]
            assert is_prime(p) and p.bit_length() == e["k"] and p % 3 == 1
            assert w != 1 and pow(w, 3, p) == 1
            if name == "pm":
                assert p == 2 ** e["k"] - m["c"] and m["c"] % 3 == 0
            else:
                assert 2 ** e["k"] - p > 2 ** 24
            R = 1 << 64
            assert m["n0inv"] == (-pow(p, -1, R)) % R and m["R2"] == (R * R) % p
            assert m["mu_barrett"] == (1 << (2 * e["k"])) // p
            T = tuple(m["T"])
            assert on_curve(p, m["b"], T)
            Q = T
            for j in range(1, J + 1):
                assert tuple(m["table"][j - 1]) == Q and on_curve(p, m["b"], Q)
                Q = ec_add(p, Q, T)
                n_pts += 1
            assert all(on_curve(p, m["b"], tuple(q)) for q in m["walkers"])
            n_pts += len(m["walkers"])
    return n_pts


def rng_next(s):
    s ^= s >> 12
    s ^= (s << 25) & MASK
    s ^= s >> 27
    return s, (s * 2685821657736338715) & MASK


def replay(params, lines, runs):
    i = 0
    for run in runs:
        e = params[run["k"]]["pm" if run["backend"] == "pm" else "gen"]
        p, w, half = e["p"], e["omega"], (e["p"] - 1) // 2
        table = [tuple(q) for q in e["table"]]
        x0, y0 = e["walkers"][0]

        def one(x0, y0, out):
            x0, y0 = ec_add(p, (x0, y0), table[out >> 60])
            if run["fold"]:
                x0 = min(x0, w * x0 % p, w * w % p * x0 % p)
                if y0 > half:
                    y0 = p - y0
            return x0, y0

        s = run["seed"] & MASK
        for _ in range(64):                       # untimed warm-up of the binary
            for walker in range(W):
                s, out = rng_next(s)
                if walker == 0:
                    x0, y0 = one(x0, y0, out)
        s = run["seed"] & MASK
        for step in range(run["trace_steps"]):
            for walker in range(W):
                s, out = rng_next(s)
                if walker == 0:
                    x0, y0 = one(x0, y0, out)
            f = lines[i]
            assert int(f[1]) == run["fold"] and int(f[2]) == step
            assert int(f[3]) == x0 and int(f[4]) == y0, (run, step)
            i += 1
    return i


def load(mode):
    recs = [json.loads(l) for l in open("raw_%s.jsonl" % mode)]
    head = next(r for r in recs if r["type"] == "header")
    return head, [r for r in recs if r["type"] == "cell"]


def med(v):
    return st.median(v)


def main():
    params_list = json.load(open("params.json"))
    n_pts = check_params(params_list)
    params = {e["k"]: e for e in params_list}
    trace_lines = [l.split() for l in open("trace.txt") if l.startswith("TRACE ")]
    runs = json.load(open("trace.txt.runs.json"))
    n_trace = replay(params, trace_lines, runs)

    out_tables, heads, cells_by_mode = {}, {}, {}
    for mode in ("unlocked", "locked"):
        head, cells = load(mode)
        heads[mode], cells_by_mode[mode] = head, cells
        assert len(cells) == 54 and all(c["on_curve"] == 64 for c in cells)
        idle_global = med(c["idle_core_w"] for c in cells)
        tab = {}
        for k in KS:
            for be in BACKENDS:
                for fold in (0, 1):
                    rs = [c for c in cells if c["k"] == k and c["backend"] == be and c["fold"] == fold]
                    assert len(rs) == 3
                    net_g = [(c["core_energy_uj"] * 1e-6 - idle_global * c["run_window_s"]) / c["steps"] * 1e9 for c in rs]
                    net_l = [(c["core_energy_uj"] * 1e-6 - c["idle_core_w"] * c["run_window_s"]) / c["steps"] * 1e9 for c in rs]
                    tab["%d_%s_%d" % (k, be, fold)] = {
                        "ns": round(med(c["ns_per_step"] for c in rs), 3),
                        "ns_min": round(min(c["ns_per_step"] for c in rs), 3), "ns_max": round(max(c["ns_per_step"] for c in rs), 3),
                        "nJ": round(med(net_g), 2), "nJ_min": round(min(net_g), 2), "nJ_max": round(max(net_g), 2),
                        "nJ_local": round(med(net_l), 2),
                        "P_run_W": round(med(c["core_energy_uj"] / 1e6 / c["run_window_s"] for c in rs), 3),
                    }
        out_tables[mode] = tab
    cv = []
    for mode in out_tables:
        for v in out_tables[mode].values():
            cv.append((v["nJ_max"] - v["nJ_min"]) / 2 / v["nJ"])
    noise = round(100 * med(cv), 1)
    locked, unlocked = out_tables["locked"], out_tables["unlocked"]

    def ratio(t, a, b, key):
        return t[a][key] / t[b][key]

    saving, dev_locked, dev_local, dev_unlocked, fold = {}, {}, {}, {}, {}
    for k in KS:
        for fold_mode in (0, 1):
            pm, mo = "%d_pm_%d" % (k, fold_mode), "%d_montgomery_%d" % (k, fold_mode)
            saving["%d_%d" % (k, fold_mode)] = round(100 * (1 - ratio(locked, pm, mo, "ns")), 2)
            dev_locked["%d_%d" % (k, fold_mode)] = round(100 * (ratio(locked, pm, mo, "nJ") / ratio(locked, pm, mo, "ns") - 1), 2)
            dev_local["%d_%d" % (k, fold_mode)] = round(100 * (ratio(locked, pm, mo, "nJ_local") / ratio(locked, pm, mo, "ns") - 1), 2)
            dev_unlocked["%d_%d" % (k, fold_mode)] = round(100 * (ratio(unlocked, pm, mo, "nJ") / ratio(unlocked, pm, mo, "ns") - 1), 2)
            for be in BACKENDS:
                key = "%d_%s_%d" % (k, be, fold_mode)
                if fold_mode == 1:
                    fold[key] = {"d_ns": round(locked[key]["ns"] - locked["%d_%s_0" % (k, be)]["ns"], 3),
                                 "pct_ns": round(100 * (locked[key]["ns"] / locked["%d_%s_0" % (k, be)]["ns"] - 1), 2),
                                 "d_nJ": round(locked[key]["nJ"] - locked["%d_%s_0" % (k, be)]["nJ"], 2)}
    a_all = all(v >= 10 for v in saving.values())
    hyp_a = "supports" if a_all else "refutes"
    b_locked_ok = all(abs(v) <= 3 for v in dev_locked.values())
    b_unlocked_dev = all(abs(v) > 3 for v in dev_unlocked.values())
    if b_locked_ok and b_unlocked_dev:
        hyp_b = "supports"
    elif noise <= 1.5 and not b_locked_ok:
        hyp_b = "refutes"
    else:
        hyp_b = "inconclusive"
    # Fallback model: time x (package TDP / hardware threads) against the measured net energy.
    fb = {}
    for k in KS:
        key = "%d_montgomery_0" % k
        fb[str(k)] = round(locked[key]["ns"] * (TDP_PACKAGE_W / THREADS) / locked[key]["nJ"], 2)
    # Clock check: locked / unlocked time ratio against the frequency ratio.
    clock_ratio = round(med(locked[key]["ns"] / unlocked[key]["ns"] for key in locked), 4)
    idle = {m: round(med(c["idle_core_w"] for c in cells_by_mode[m]), 3) for m in cells_by_mode}
    end_freq = [max(c["freq_khz_end"] for c in cells_by_mode["locked"] if c["k"] == k and c["backend"] == "pm") for k in KS]
    out = {
        "ok": True, "task": "T-1891", "no_sub_sqrt_claim": True,
        "trace_points_checked": n_trace, "curve_points_checked": n_pts, "cells_per_mode": 54,
        "locked_end_freq_khz": end_freq, "clock_ratio_locked_over_unlocked": clock_ratio,
        "clock_ratio_expected": round(2894.4 / 2400.0, 4),
        "idle_core_W_median": idle, "energy_noise_halfwidth_pct": noise,
        "hyp_a_saving_pct_pm_over_montgomery_locked": saving, "hyp_a": hyp_a,
        "hyp_b_dev_pct_locked": dev_locked, "hyp_b_dev_pct_locked_local_baseline": dev_local,
        "hyp_b_dev_pct_unlocked": dev_unlocked, "hyp_b": hyp_b,
        "fold_overhead_locked": fold, "fallback_overestimate_factor": fb,
        "table_locked": locked, "table_unlocked": unlocked,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out))


if __name__ == "__main__":
    main()

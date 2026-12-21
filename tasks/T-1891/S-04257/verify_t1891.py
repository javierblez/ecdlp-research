#!/usr/bin/env python3
"""Stdlib verifier for T-1891 partial result (single-core ns/step + 16-core RAPL attempt)."""
import json
import math
import os
import statistics
import time

HERE = os.path.dirname(os.path.abspath(__file__))
T0 = time.time()

def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

def med(xs):
    return statistics.median(xs)

def mean(xs):
    return statistics.mean(xs)

def sem(xs):
    return statistics.stdev(xs) / math.sqrt(len(xs)) if len(xs) > 1 else 0.0

def main():
    params = json.load(open(os.path.join(HERE, "params.json")))
    timing = json.load(open(os.path.join(HERE, "timing_single_core.json")))
    energy = json.load(open(os.path.join(HERE, "energy_parallel.json")))

    # Verify modulus and lambda certificates.
    checks = 0
    for k in (32, 44, 52):
        pm = params["cells"][str(k)]["pm"]
        assert pm["p"] == (1 << k) - pm["c"]
        assert is_prime(pm["p"]) and pm["p"] % 3 == 1
        gen = params["cells"][str(k)]["mont"]
        assert gen["p"] == params["cells"][str(k)]["barrett"]["p"]
        assert is_prime(gen["p"]) and gen["p"] % 3 == 1
        assert gen["p"] != pm["p"] and gen["p"].bit_length() == k
        for kind in ("pm", "mont", "barrett"):
            q = params["cells"][str(k)][kind]
            assert q["lam"] != 1 and pow(q["lam"], 3, q["p"]) == 1
            assert pow(q["lam"], 2, q["p"]) == q["lam2"]
            checks += 1

    rows = timing["rows"]
    assert len(rows) == 180
    cells = {}
    for r in rows:
        assert r["N"] >= 10_000_000
        key = (r["mode"], r["k"], r["kind"], r["fold"])
        cells.setdefault(key, []).append(r)

    timing_summary = {}
    for mode in ("locked", "unlocked"):
        for k in (32, 44, 52):
            for kind in ("pm", "mont", "barrett"):
                for fold in (0, 1):
                    rs = cells[(mode, k, kind, fold)]
                    assert len(rs) == 5
                    ns = [r["ns_per_step"] for r in rs]
                    freqs = [r["freq_after_khz"] for r in rs]
                    timing_summary[(mode, k, kind, fold)] = {
                        "ns_med": med(ns), "ns_sem": sem(ns), "freq_med": med(freqs),
                    }

    def tmed(mode, k, kind, fold):
        return timing_summary[(mode, k, kind, fold)]["ns_med"]

    savings_locked = {}
    a_fold = True
    a_plain = True
    for k in (32, 44, 52):
        for fold, tag in ((1, "fold"), (0, "plain")):
            pm = tmed("locked", k, "pm", fold)
            mo = tmed("locked", k, "mont", fold)
            sav = (mo - pm) / mo
            savings_locked["%d_%s" % (k, tag)] = round(sav, 6)
            if sav < 0.10:
                if fold:
                    a_fold = False
                else:
                    a_plain = False

    # Verify energy rows are internally consistent and summarize with uncertainty.
    erows = energy["rows"]
    assert len(erows) == 120
    ecells = {}
    for r in erows:
        assert r["nthreads"] == 16
        assert r["total_steps"] == 16 * r["N_per_thread"]
        assert r["N_per_thread"] >= 10_000_000
        ecells.setdefault((r["mode"], r["k"], r["kind"], r["fold"]), []).append(r)
    energy_relsem_max = 0.0
    for key, rs in ecells.items():
        assert len(rs) == 5
        js = [r["j_per_step"] for r in rs]
        rel = abs(sem(js) / mean(js)) if mean(js) else 1.0
        energy_relsem_max = max(energy_relsem_max, rel)

    def emed(mode, k, kind, fold):
        return med([r["j_per_step"] for r in ecells[(mode, k, kind, fold)]])

    ratios = {}
    for mode in ("locked", "unlocked"):
        for k in (32, 44, 52):
            r_ns = tmed(mode, k, "pm", 1) / tmed(mode, k, "mont", 1)
            r_e = emed(mode, k, "pm", 1) / emed(mode, k, "mont", 1)
            ratios["%s_%d" % (mode, k)] = {
                "R_ns": round(r_ns, 4), "R_E": round(r_e, 4),
                "dev_pct": round((r_e / r_ns - 1.0) * 100.0, 1),
            }

    locked_freqs = []
    unlocked_freqs = []
    for (mode, k, kind, fold), v in timing_summary.items():
        if mode == "locked":
            locked_freqs.append(v["freq_med"])
        else:
            unlocked_freqs.append(v["freq_med"])
    assert abs(med(locked_freqs) - 2395477.0) < 25000.0
    assert abs(med(unlocked_freqs) - 2894536.0) < 30000.0
    assert energy["selftest_bad"] == 0

    out = {
        "task": "T-1891",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "outcome": "inconclusive",
        "modulus_certificates": checks,
        "timing_rows": len(rows),
        "energy_rows": len(erows),
        "locked_freq_median_khz": round(med(locked_freqs), 1),
        "unlocked_freq_median_khz": round(med(unlocked_freqs), 1),
        "hypothesis_a_fold": a_fold,
        "hypothesis_a_plain": a_plain,
        "hypothesis_b_tested": False,
        "fold_savings_locked": savings_locked,
        "energy_relsem_max_pct": round(energy_relsem_max * 100.0, 1),
        "energy_ratio_dev_pct": {"%s_%d" % (m, k): ratios["%s_%d" % (m, k)]["dev_pct"]
                                 for m in ("locked", "unlocked") for k in (32, 44, 52)},
        "verify_s": round(time.time() - T0, 4),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))

if __name__ == "__main__":
    main()

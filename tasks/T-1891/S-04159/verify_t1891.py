#!/usr/bin/env python3
"""Stdlib checker for the T-1891 timing table. Energy was not measured."""
import json
import os
import time

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    t0 = time.monotonic()
    rows = json.load(open(os.path.join(HERE, "timing.json")))
    assert len(rows) == 18
    by = {}
    for row in rows:
        assert row["k"] in (32, 44, 52)
        assert row["kind"] in ("pm", "mont", "barrett")
        assert row["fold"] in (0, 1)
        assert len(row["reps"]) == 5
        med = sorted(row["reps"])[2]
        assert abs(med - row["ns_median"]) < 1e-9
        assert min(row["reps"]) == row["ns_min"] and max(row["reps"]) == row["ns_max"]
        by[(row["k"], row["kind"], row["fold"])] = row
    savings = {}
    a_fold = True
    a_plain = True
    for k in (32, 44, 52):
        for fold, flag_name in ((1, "fold"), (0, "plain")):
            pm = by[(k, "pm", fold)]["ns_median"]
            mont = by[(k, "mont", fold)]["ns_median"]
            sav = (mont - pm) / mont
            savings["%d_%s" % (k, flag_name)] = round(sav, 6)
            if sav < 0.10:
                if fold:
                    a_fold = False
                else:
                    a_plain = False
    out = {
        "task": "T-1891",
        "ok": True,
        "no_sub_sqrt_claim": True,
        "rapl_available": False,
        "dvfs_locked": False,
        "hypothesis_a_fold": a_fold,
        "hypothesis_a_plain": a_plain,
        "hypothesis_b_tested": False,
        "fold_savings": savings,
        "verdict": "inconclusive",
        "verify_s": round(time.monotonic() - t0, 4),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(out, separators=(",", ":")))


if __name__ == "__main__":
    main()

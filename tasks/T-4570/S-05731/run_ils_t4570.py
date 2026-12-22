#!/usr/bin/env python3
"""T-4570 pipeline: (1) rerun the Sidon arm (arm 1) for all 24 jobs with the timeline-recording
binary, check that it reproduces T-3981 exactly, and write each run's Sidon-valid fraction
every 100 rounds to timeline_<r>_<m>_<rep>.txt; (2) run the fresh-random control arm (arm 3) with
those timelines.  Usage: run_ils_t4570.py <sidon|rate> [parallel]"""
import json
import os
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

HERE = "/tmp/opencode/ecdlp/t3981"
PANEL = {48: [9029, 9041, 9043, 36871, 36877, 36887], 64: [16139, 16141, 16183, 65537, 65539, 65543]}


def main():
    mode, par = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 8
    jobs = [(r, m, rep) for m in PANEL for r in PANEL[m] for rep in (0, 1)]
    t0 = time.time()

    def run(job):
        r, m, rep = job
        if mode == "sidon":
            cmd = [f"{HERE}/ils", str(r), str(m), "1", str(rep), "3000"]
        else:
            cmd = [f"{HERE}/ils", str(r), str(m), "3", str(rep), "3000", "48", "4", f"{HERE}/timeline_{r}_{m}_{rep}.txt"]
        t = time.time()
        p = subprocess.run(cmd, capture_output=True, text=True, check=True)
        d = json.loads(p.stdout.strip().splitlines()[-1])
        d["wall_s"] = round(time.time() - t, 1)
        return d

    out = []
    with ThreadPoolExecutor(par) as ex:
        for d in ex.map(run, jobs):
            out.append(d)
            if mode == "sidon":
                open(f"{HERE}/timeline_{d['r']}_{d['m']}_{d['rep']}.txt", "w").write("\n".join("%.9f" % v for v in d["nb_timeline"]) + "\n")
                print("sidon r=%d m=%d rep=%d: timeline %d entries, %.6f .. %.6f, M_best %.5f, %.1f s" % (
                    d["r"], d["m"], d["rep"], len(d["nb_timeline"]), d["nb_timeline"][0], d["nb_timeline"][-1], d["M_best"], d["wall_s"]), flush=True)
            else:
                print("rate  r=%d m=%d rep=%d: f mean %.6f [%.6f, %.6f], draws/round %.0f, short %d, M_best %.5f, %.1f s" % (
                    d["r"], d["m"], d["rep"], d["rate_f_mean"], d["rate_f_min"], d["rate_f_max"], d["mean_draws_per_round"], d["short_rounds"], d["M_best"], d["wall_s"]), flush=True)
    out.sort(key=lambda d: (d["r"], d["m"], d["rep"]))
    name = "sidon_timelines.jsonl" if mode == "sidon" else "runs_t4570.jsonl"
    with open(f"{HERE}/{name}", "w") as fh:
        for d in out:
            fh.write(json.dumps(d) + "\n")
    if mode == "sidon":
        ref = {(d["r"], d["m"], d["arm"], d["rep"]): d for d in map(json.loads, open(f"{HERE}/runs.jsonl")) if d["arm"] == 1}
        same = sum(d["best_set"] == ref[(d["r"], d["m"], 1, d["rep"])]["best_set"] and abs(d["M_best"] - ref[(d["r"], d["m"], 1, d["rep"])]["M_best"]) < 1e-12 for d in out)
        print("regression: the Sidon arm reproduces T-3981 in %d of %d runs" % (same, len(out)))
    print("total %.0f s" % (time.time() - t0))


if __name__ == "__main__":
    main()

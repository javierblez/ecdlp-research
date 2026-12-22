#!/usr/bin/env python3
"""T-4570, arm 4 (fixed-hash rate-matched filter): run all 24 jobs (12 cells, 2 replicates) with
the timeline of the Sidon arm of the same cell and replicate.  Output: runs_t4570_static.jsonl.
Usage: run_ils_t4570_arm4.py <binary> [parallel]"""
import json
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

HERE = "/tmp/opencode/ecdlp/t3981"
PANEL = {48: [9029, 9041, 9043, 36871, 36877, 36887], 64: [16139, 16141, 16183, 65537, 65539, 65543]}


def main():
    binary = sys.argv[1]
    par = int(sys.argv[2]) if len(sys.argv) > 2 else 8
    jobs = [(r, m, rep) for m in PANEL for r in PANEL[m] for rep in (0, 1)]
    t0 = time.time()

    def run(job):
        r, m, rep = job
        t = time.time()
        p = subprocess.run([binary, str(r), str(m), "4", str(rep), "3000", "48", "4", f"{HERE}/timeline_{r}_{m}_{rep}.txt"],
                           capture_output=True, text=True, check=True)
        d = json.loads(p.stdout.strip().splitlines()[-1])
        d["wall_s"] = round(time.time() - t, 1)
        return d

    out = []
    with ThreadPoolExecutor(par) as ex:
        for d in ex.map(run, jobs):
            out.append(d)
            print("static r=%d m=%d rep=%d: admissible mean %.1f [min %d, max %d], frozen %d, restarts %d, M_best %.5f, %.1f s" % (
                d["r"], d["m"], d["rep"], d["rate4_mean"], d["rate4_min"], d["rate4_max"], d["frozen_rounds"], d["restarts"],
                d["M_best"], d["wall_s"]), flush=True)
    out.sort(key=lambda d: (d["r"], d["m"], d["rep"]))
    with open(f"{HERE}/runs_t4570_static.jsonl", "w") as fh:
        for d in out:
            fh.write(json.dumps(d) + "\n")
    print("total %.0f s" % (time.time() - t0))


if __name__ == "__main__":
    main()

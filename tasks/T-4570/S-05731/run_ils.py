#!/usr/bin/env python3
"""Run the T-3981 searches: 12 cells x 2 arms x 2 replicates, in parallel processes.

Usage: run_ils.py <rounds> <out.jsonl> [parallel]
Every run line of the binary is stored verbatim (starter, best set, counters, recomputed M).
"""
import json
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

HERE = "/tmp/opencode/ecdlp/t3981"
PANEL = {48: [9029, 9041, 9043, 36871, 36877, 36887], 64: [16139, 16141, 16183, 65537, 65539, 65543]}


def main():
    rounds, out = int(sys.argv[1]), sys.argv[2]
    par = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    jobs = [(r, m, arm, rep) for m in PANEL for r in PANEL[m] for arm in (0, 1) for rep in (0, 1)]
    t0 = time.time()

    def run(job):
        r, m, arm, rep = job
        t = time.time()
        p = subprocess.run([f"{HERE}/ils", str(r), str(m), str(arm), str(rep), str(rounds)],
                           capture_output=True, text=True, check=True)
        d = json.loads(p.stdout)
        d["wall_s"] = round(time.time() - t, 2)
        return d

    with ThreadPoolExecutor(par) as ex, open(out, "w") as fh:
        for d in ex.map(run, jobs):
            fh.write(json.dumps(d) + "\n")
            fh.flush()
            print("m=%d r=%d arm=%d rep=%d  M_start %.5f  M_best %.5f  impr %4d kicks %4d restarts %3d frozen %4d  %.1fs" % (
                d["m"], d["r"], d["arm"], d["rep"], d["M_start"], d["M_best"], d["improvements"], d["kicks"],
                d["restarts"], d["frozen_rounds"], d["wall_s"]), flush=True)
    print("total %.1f s" % (time.time() - t0))


if __name__ == "__main__":
    main()

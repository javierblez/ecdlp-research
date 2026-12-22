#!/usr/bin/env python3
"""Exploratory (not part of the pre-registered verdict): the m = 8 cells at three times the budget."""
import json, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
jobs = [(r, 8, run) for r in (4093, 8209, 16363) for run in range(100, 106)]
t0 = time.time()
def run(job):
    r, m, run = job
    p = subprocess.run([sys.executable, "search_t3592.py", str(r), str(m), str(run), str(run + 1), "60000"], capture_output=True, text=True, check=True)
    return json.loads(p.stdout.strip().splitlines()[-1])
with ThreadPoolExecutor(12) as ex, open("runs_supp.jsonl", "w") as fh:
    for d in ex.map(run, jobs):
        fh.write(json.dumps(d) + "\n"); fh.flush()
        print("r=%d m=%d run=%d budget=%d M2 %.4f (%.0f s)" % (d["r"], d["m"], d["run"], d["evaluations"], d["M2"], time.time() - t0), flush=True)

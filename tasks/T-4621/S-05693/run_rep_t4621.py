#!/usr/bin/env python3
"""Exploratory replicate for T-4621 (not part of the pre-registered verdict): a second block of
20 runs per cell (run indices 20 to 39) with the unchanged T-3592 search, to measure how much the
search median moves between blocks of 20 runs.  Usage: run_rep_t4621.py [parallel]"""
import hashlib
import json
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

CELLS = [(4093, 8), (4093, 12), (4093, 16), (16363, 9), (16363, 14), (16363, 19)]
RUNS, FIRST, BUDGET = 20, 20, 20000
T3592_SHA256 = "241f1c71526567a8884722acc01196ad44039f7b7c8a9886d7749cef437a6184"


def main():
    par = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    assert hashlib.sha256(open("search_t3592.py", "rb").read()).hexdigest() == T3592_SHA256
    jobs = [(r, m, run) for r, m in CELLS for run in range(FIRST, FIRST + RUNS)]
    t0 = time.time()

    def run(job):
        r, m, i = job
        p = subprocess.run([sys.executable, "search_t3592.py", str(r), str(m), str(i), str(i + 1), str(BUDGET)],
                           capture_output=True, text=True, check=True)
        return json.loads(p.stdout.strip().splitlines()[-1])

    results = []
    with ThreadPoolExecutor(par) as ex:
        for d in ex.map(run, jobs):
            results.append(d)
    results.sort(key=lambda d: (d["r"], d["m"], d["run"]))
    with open("runs_rep_t4621.jsonl", "w") as fh:
        for d in results:
            fh.write(json.dumps(d) + "\n")
    print("total %.0f s, %d runs" % (time.time() - t0, len(results)))


if __name__ == "__main__":
    main()

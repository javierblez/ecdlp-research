#!/usr/bin/env python3
"""Driver: run the T-4621 searches (6 cells x 20 runs) with the unchanged T-3592 search program.

The search program is search_t3592.py, byte-identical to the file of the verified T-3592
submission (the driver checks the sha256).  Cells: (4093, 8), (4093, 12), (4093, 16),
(16363, 9), (16363, 14), (16363, 19); run indices 0 to 19; 20000 exact evaluations.
Usage: run_search_t4621.py [parallel]
"""
import hashlib
import json
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

CELLS = [(4093, 8), (4093, 12), (4093, 16), (16363, 9), (16363, 14), (16363, 19)]
RUNS = 20
BUDGET = 20000
T3592_SHA256 = "241f1c71526567a8884722acc01196ad44039f7b7c8a9886d7749cef437a6184"


def main():
    par = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    digest = hashlib.sha256(open("search_t3592.py", "rb").read()).hexdigest()
    assert digest == T3592_SHA256, "search_t3592.py differs from the T-3592 file: " + digest
    jobs = [(r, m, run) for r, m in CELLS for run in range(RUNS)]
    t0 = time.time()

    def run(job):
        r, m, i = job
        t = time.time()
        p = subprocess.run([sys.executable, "search_t3592.py", str(r), str(m), str(i), str(i + 1), str(BUDGET)],
                           capture_output=True, text=True, check=True)
        d = json.loads(p.stdout.strip().splitlines()[-1])
        d["wall_s"] = round(time.time() - t, 1)
        return d

    results = []
    with ThreadPoolExecutor(par) as ex:
        for d in ex.map(run, jobs):
            results.append(d)
            print("r=%d m=%2d run=%2d  M2 %.4f  impr %4d kicks %4d restarts %3d fresh %d  %.0f s  (%.0f s elapsed)" % (
                d["r"], d["m"], d["run"], d["M2"], d["improvements"], d["kicks"], d["restarts"], d["fresh_starts"],
                d["wall_s"], time.time() - t0), flush=True)
    results.sort(key=lambda d: (d["r"], d["m"], d["run"]))
    with open("runs_t4621.jsonl", "w") as fh:
        for d in results:
            fh.write(json.dumps(d) + "\n")
    print("total %.0f s, %d runs" % (time.time() - t0, len(results)))


if __name__ == "__main__":
    main()

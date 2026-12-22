#!/usr/bin/env python3
"""Driver: run the T-3592 searches (6 cells x 20 runs) in parallel processes and merge the output."""
import json
import sys
import time
from concurrent.futures import ThreadPoolExecutor

RS = (4093, 8209, 16363)
MS = (8, 16)
RUNS = 20
BUDGET = 20000


def main():
    par = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    jobs = [(r, m, run) for r in RS for m in MS for run in range(RUNS)]
    t0 = time.time()
    results = []

    def run(job):
        r, m, run = job
        out = subprocess_run(r, m, run)
        return json.loads(out.strip().splitlines()[-1])

    def subprocess_run(r, m, run):
        import subprocess
        p = subprocess.run([sys.executable, "search_t3592.py", str(r), str(m), str(run), str(run + 1), str(BUDGET)],
                           capture_output=True, text=True, check=True)
        return p.stdout

    with ThreadPoolExecutor(par) as ex:
        for d in ex.map(run, jobs):
            results.append(d)
            print("r=%d m=%2d run=%2d  M2 %.4f  impr %4d kicks %4d restarts %3d fresh %d  (%.0f s elapsed)" % (
                d["r"], d["m"], d["run"], d["M2"], d["improvements"], d["kicks"], d["restarts"], d["fresh_starts"],
                time.time() - t0), flush=True)
    results.sort(key=lambda d: (d["r"], d["m"], d["run"]))
    with open("runs.jsonl", "w") as fh:
        for d in results:
            fh.write(json.dumps(d) + "\n")
    print("total %.0f s, %d runs" % (time.time() - t0, len(results)))


if __name__ == "__main__":
    main()

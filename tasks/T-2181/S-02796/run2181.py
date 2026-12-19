#!/usr/bin/env python3
"""Run the fresh T-2181 engine on the ten 36-bit S-02372 curves: J in {64,256,1024},
m in {1,4,16}, both arms, 100 sessions per curve-cell (18,000 sessions)."""
import json, os, subprocess, sys, time
from concurrent.futures import ProcessPoolExecutor, as_completed
HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, 'rho2181.exe')
CURVES = os.path.join(HERE, 'curves36.txt')
SESSIONS = 100
SEEDBASE = 21810000
JOBS = [(ci, J, m, arm) for ci in range(10) for J in (64, 256, 1024)
        for m in (1, 4, 16) for arm in ('rand', 'det')]

def one(job):
    ci, J, m, arm = job
    t0 = time.time()
    p = subprocess.run([EXE, CURVES, str(ci), str(J), str(m), arm, str(SESSIONS), str(SEEDBASE)],
                       capture_output=True, text=True)
    rows = []
    for l in p.stdout.splitlines():
        l = l.strip()
        if l.startswith('{'):
            rows.append(json.loads(l))
    return (job, rows, round(time.time() - t0, 2), p.returncode, p.stderr[-200:])

def main():
    out = os.path.join(HERE, 'rows2181.jsonl')
    t0 = time.time(); done = 0; total = 0
    with open(out, 'w', encoding='utf-8', newline='\n') as fh, ProcessPoolExecutor(max_workers=20) as ex:
        futs = {ex.submit(one, j): j for j in JOBS}
        for fu in as_completed(futs):
            job, rows, dt, rc, err = fu.result()
            if rc != 0 or len(rows) != SESSIONS:
                raise SystemExit('job failed %r rc=%r nrows=%d err=%r' % (job, rc, len(rows), err))
            for r in rows:
                fh.write(json.dumps(r, separators=(',', ':')) + '\n')
            done += 1; total += len(rows)
            if done % 20 == 0 or done == len(JOBS):
                print('jobs %d/%d rows %d elapsed %.1fs' % (done, len(JOBS), total, time.time() - t0), flush=True)
    print('ALL DONE rows', total, 'elapsed', round(time.time() - t0, 1))

if __name__ == '__main__':
    main()

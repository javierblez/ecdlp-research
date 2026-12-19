#!/usr/bin/env python3
"""T-1822 (filed under T-0001): trail policy at 48 bits on the G6 walk.
Cells: POLICY {0 continuous, 1 restart-at-DP, 2 restart-at-DP+cycle} x
DB {10,12,14} x J {256,1024} x 200 instances (8 certified 48-bit j=0 curves x
25 targets). x = 2^DB/(6J) spans 0.167..10.7 (factor 64).
Resume-capable: rows appended to runs_t1822.tsv, completed jobs skipped.
"""
import json, subprocess, sys, os
from concurrent.futures import ProcessPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
SETS = json.load(open(os.path.join(HERE, 'inst48_t1822.json')))['instances']
MAXADDS = 200000000
ESCW, A, EMODE = 4, 6, 0
CELLS = [(pol, 256, DB) for pol in (0, 1, 2) for DB in (10, 12, 14)]
NF = 42

def one(job):
    pol, J, DB, i, d = job
    seed = (i * 1000003 + 48 * 61 + pol * 7919) & 0xFFFFFFFF
    cmd = [os.path.join(HERE, 'g6p'), str(A), str(EMODE), str(d['p']), '0', str(d['b']),
           str(d['beta']), str(d['r']), str(d['lam']),
           str(d['Px']), str(d['Py']), str(d['Qx']), str(d['Qy']),
           str(J), str(DB), '8', str(ESCW), str(seed), str(MAXADDS), str(pol)]
    t = subprocess.run(cmd, capture_output=True, text=True).stdout.split()
    if len(t) != NF: return None
    ok = 1 if (int(t[0]) == 1 and int(t[1]) == d['n']) else 0
    return '\t'.join(['t1822', str(pol), str(J), str(DB), str(i),
                      str(d['curve']), str(ok), str(d['r']), str(seed)] + t)

def main():
    nw = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    path = os.path.join(HERE, 'runs_t1822.tsv')
    have = set()
    if os.path.exists(path):
        for l in open(path):
            t = l.split('\t')
            if len(t) > 8 and t[0] == 't1822':
                have.add((int(t[1]), int(t[2]), int(t[3]), int(t[4])))
    jobs = []
    for (pol, J, DB) in CELLS:
        for i, d in enumerate(SETS):
            if (pol, J, DB, i) in have: continue
            jobs.append((pol, J, DB, i, d))
    print('have %d rows; queued %d jobs' % (len(have), len(jobs)), flush=True)
    done = 0
    with open(path, 'a') as f, ProcessPoolExecutor(max_workers=nw) as ex:
        for res in ex.map(one, jobs, chunksize=1):
            done += 1
            if res: f.write(res + '\n')
            if done % 100 == 0:
                print('done %d of %d' % (done, len(jobs)), flush=True); f.flush()
    print('finished', done, flush=True)

if __name__ == '__main__':
    main()

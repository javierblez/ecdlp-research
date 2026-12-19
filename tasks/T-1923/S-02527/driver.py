#!/usr/bin/env python3
"""T-1923 grid. Paired design: one instance = (curve, target); every cell runs the same 60
instances, so the DB contrast and the escape contrast are both within instance.

The trail cap is held at a FIXED 2^16 additions without a distinguished point in every cell, by
setting capmult = 2^(16-DB). A cap written as capmult*2^DB with capmult constant would move by a
factor of 64 across this DB contrast and would confound it.
"""
import importlib.util, json, os, subprocess, sys
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('c', os.path.join(HERE, 'common.py'))
C = importlib.util.module_from_spec(spec); spec.loader.exec_module(C)

NCURVE, NTGT = 10, 15
JS = (32, 64, 128, 256, 512)
DBS = (7, 13)
EMODES = (2, 1)          # 2 = index+1 class-functional, 1 = random-different
CAPADDS = 18             # cap = 2^CAPADDS additions without a DP, identical in every cell
MAXADDS = 120 << 20
ESCW = 4
MTAB = 1

def job(t):
    ci, k, J, DB, em, cu, n, Q = t
    p, r, b, beta, lam = cu['p'], cu['r'], cu['b'], cu['beta'], cu['lam']
    P = tuple(cu['P'])
    capmult = 1 << (CAPADDS - DB)
    seed = (1923 * 7919 + ci * 131071 + k * 1000003 + J * 101 + DB * 7 + em) & ((1 << 64) - 1)
    args = [os.path.join(HERE, 'g6'), '6', str(em), str(p), '0', str(b), str(beta), str(r), str(lam),
            str(P[0]), str(P[1]), str(Q[0]), str(Q[1]), str(J), str(DB), str(capmult), str(ESCW),
            str(seed), str(MAXADDS), str(MTAB)]
    out = subprocess.run(args, capture_output=True, text=True, cwd=HERE)
    f = out.stdout.strip().split('\t')
    if len(f) < 10: return (ci, k, J, DB, em, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    g = [int(x) for x in f[:10]]
    ok = 1 if (g[0] == 1 and g[1] == n) else 0
    return (ci, k, J, DB, em, ok, g[0], g[1], g[2], g[3], g[4], g[5], g[6], g[7], g[8], g[9])

def main():
    nproc = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    cs = C.curves(NCURVE)
    jobs = []
    for ci, cu in enumerate(cs):
        p, r = cu['p'], cu['r']
        P = tuple(cu['P'])
        for k in range(NTGT):
            n = C.target(ci, k, r)
            Q = C.ec_mul(n, P, p, 0)
            for J in JS:
                for DB in DBS:
                    for em in EMODES:
                        jobs.append((ci, k, J, DB, em, cu, n, Q))
    print('jobs', len(jobs), flush=True)
    out = open(os.path.join(HERE, 'runs_final.tsv'), 'w')
    done = 0
    with ProcessPoolExecutor(max_workers=nproc) as ex:
        for rr in ex.map(job, jobs, chunksize=4):
            out.write('\t'.join(str(v) for v in rr) + '\n')
            done += 1
            if done % 100 == 0:
                out.flush(); print('done', done, flush=True)
    out.close()
    print('finished', done, flush=True)

if __name__ == '__main__': main()

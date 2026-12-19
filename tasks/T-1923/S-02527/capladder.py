#!/usr/bin/env python3
"""Cap ladder at J = 32 only. The cap truncates cost from above, so if the measured ratio keeps
rising with the cap the J = 32 excess is a lower bound rather than a converged value."""
import importlib.util, math, os, subprocess, sys
from concurrent.futures import ProcessPoolExecutor
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location('c', os.path.join(HERE, 'common.py'))
C = importlib.util.module_from_spec(spec); spec.loader.exec_module(C)
J, NCURVE, NTGT, ESCW, MTAB = 32, 10, 15, 4, 1
def job(t):
    ci, k, DB, em, capadds, cu, n, Q = t
    P = tuple(cu['P'])
    args = [os.path.join(HERE, 'g6'), '6', str(em), str(cu['p']), '0', str(cu['b']), str(cu['beta']),
            str(cu['r']), str(cu['lam']), str(P[0]), str(P[1]), str(Q[0]), str(Q[1]), str(J), str(DB),
            str(1 << (capadds - DB)), str(ESCW),
            str((1923 * 7919 + ci * 131071 + k * 1000003 + J * 101 + DB * 7 + em) & ((1 << 64) - 1)),
            str(400 << 20), str(MTAB)]
    f = subprocess.run(args, capture_output=True, text=True, cwd=HERE).stdout.strip().split('\t')
    g = [int(x) for x in f[:10]]
    return (ci, k, DB, em, capadds, 1 if (g[0] == 1 and g[1] == n) else 0, g[1], g[2], g[7])
def main():
    cs = C.curves(NCURVE); jobs = []
    for ci, cu in enumerate(cs):
        P = tuple(cu['P'])
        for k in range(NTGT):
            n = C.target(ci, k, cu['r']); Q = C.ec_mul(n, P, cu['p'], 0)
            for capadds in (16, 18, 20, 22):
                for DB in (7, 13):
                    for em in (2, 1):
                        jobs.append((ci, k, DB, em, capadds, cu, n, Q))
    print('jobs', len(jobs), flush=True)
    out = open(os.path.join(HERE, 'capladder2.tsv'), 'w')
    with ProcessPoolExecutor(max_workers=5) as ex:
        for rr in ex.map(job, jobs, chunksize=4):
            out.write('\t'.join(str(v) for v in rr) + '\n')
    out.close(); print('finished', flush=True)
if __name__ == '__main__': main()

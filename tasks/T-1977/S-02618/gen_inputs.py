#!/usr/bin/env python3
"""Build targets.tsv and configs.tsv for the T-1977 baseline engine.

22 cells (400 solves each = 80 reps x 5 certified 24-bit curves):
  16 core cells: DB in {4,6,8,10} x w in {1,16} x capmult in {1,4}, J=64
   2 bridge cells: w=4 at (DB=6,J=64,cap=4) and (DB=10,J=64,cap=1)
   4 J cells: J in {16,256} at the two bridge base configurations
"""
import json, os

HERE = os.path.dirname(os.path.abspath(__file__))

def main():
    data = json.load(open(os.path.join(HERE, 'curves.json'), encoding='utf-8'))
    curves = data['curves']
    with open(os.path.join(HERE, 'targets.tsv'), 'w', encoding='ascii', newline='\n') as f:
        for c in curves:
            for rep, k in enumerate(c['targets']):
                f.write('\t'.join(map(str, (c['id'], rep, k, c['p'], c['a'], c['b'], c['r'], c['P'][0], c['P'][1]))) + '\n')
    configs = []
    def add(db, jt, w, capmult):
        configs.append({'db': db, 'J': jt, 'w': w, 'capmult': capmult, 'cap': capmult << db})
    for db in (4, 6, 8, 10):
        for w in (1, 4, 16):
            for capmult in (1, 4):
                add(db, 64, w, capmult)
    for db in (6, 10):
        for jt in (16, 256):
            add(db, jt, 4, 4)
    assert len(configs) == 28
    with open(os.path.join(HERE, 'configs.tsv'), 'w', encoding='ascii', newline='\n') as f:
        for cid, c in enumerate(configs):
            c['cell'] = cid
            f.write('\t'.join(map(str, (cid, c['db'], c['J'], c['w'], c['capmult'], c['cap']))) + '\n')
    json.dump({'schema': 't1977.configs/1', 'cells': configs, 'solves_per_cell': 400, 'curves': len(curves), 'reps_per_curve': data['reps_per_curve']},
              open(os.path.join(HERE, 'configs.json'), 'w', encoding='utf-8'), separators=(',', ':'))
    print('targets', len(curves) * data['reps_per_curve'], 'configs', len(configs), 'total rows', len(curves) * data['reps_per_curve'] * len(configs))

if __name__ == '__main__':
    main()

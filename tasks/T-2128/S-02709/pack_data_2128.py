#!/usr/bin/env python3
# Slim + pack T-2128 exploration output into data_d5_2128.json.lzma.b85 for independent verification.
import base64, hashlib, json, lzma
src = json.load(open('explore_d5_out.json', encoding='utf-8'))
cells = []
for c in src['cells']:
    cells.append({
        'A': c['A'], 'p': c['p'], 'm': c['modulus'], 'g': c['root'], 'c2': c['c2'], 'c3': c['c3'],
        'univ': c['univ'], 'extra': c['extra'], 'over': c['over'],
        'lift_univ': c['lift_univ'], 'frob': c['frob_closed'], 'inv_ok': c['inv_ok'], 'closure_ok': c['closure_ok'],
        'pairs': [[r['a'], r['b'], r['dg'], 1 if r['lift'] else 0, 1 if r['univ'] else 0] for r in c['pairs']],
        'dg_extra_hist': c['dg_extra_hist'],
    })
cats = {}
for key, cat in src['exception_catalogs'].items():
    A, p = cat['A'], cat['p']
    # shipped Hensel lift g2 from exploration isn't stored in cat; recover from cell by recomputing? Store placeholder absent;
    # we will add g2 in final census script; for now derive not available, put None and fix in build_final.
    cats[key] = {
        'A': A, 'p': p, 'g2': cat['g2'], 'num_orbits': cat['num_orbits'], 'union_size': cat['union_size'],
        'orbit_size_hist': cat['orbit_size_hist'], 'intersection_hist': cat['intersection_hist'],
        'orbits': [{'size': o['size'], 'actual': [list(x) for x in o['actual']], 'dgs': o['dgs']} for o in cat['orbits']],
        'bad_union': cat['bad_union'], 'orb_over': cat['orb_over'], 'dg_union_hist': cat['dg_union_hist'],
    }
slim = {'schema': 't2128.d5/1', 'cells': cells, 'exception_catalogs': cats, 'summary': src['summary']}
json.dump(slim, open('slim_d5.json', 'w'), separators=(',', ':'))
raw = open('slim_d5.json', 'rb').read()
z = lzma.compress(raw, preset=9); b85 = base64.b85encode(z)
open('data_d5_2128.json.lzma.b85', 'wb').write(b85)
print('slim raw', len(raw), 'lzma', len(z), 'b85', len(b85), 'sha_raw', hashlib.sha256(raw).hexdigest(), 'sha_b85', hashlib.sha256(b85).hexdigest())

#!/usr/bin/env python3
# Arm A data-only extraction from T-2078/S-02668 rows (own rows, no peer code executed).
# Outputs armA_cells_2089.json with per-cell stats and per-curve D = mean_rounds_c - T0_c/w,
# per-curve capped/adds for curve-cluster bootstrap of Arm A fits and restart-fraction regressions.
import json, math, statistics, struct

CUR = json.load(open('curves_t2089.json'))['curves']
T0 = [math.sqrt(math.pi * c['r'] / 2.0) for c in CUR]
JL = [64, 1024]; CL = [2, 4]; DL = [10, 12, 14]; WL = [1, 4, 16, 64]
NC = 5; NS = 40
raw = open(r'C:\Users\ZZARTY\AppData\Local\Temp\opencode\t2078work\rows.bin', 'rb').read()
assert len(raw) == 2 * 2 * 3 * 4 * 5 * 40 * 25
cells = []
idx = 0
for ji, J in enumerate(JL):
    for ci, capm in enumerate(CL):
        for di, db in enumerate(DL):
            for wi, w in enumerate(WL):
                # collect per curve
                per_curve = []
                tot_cap = tot_add = 0
                all_adds = []; all_rnd = []; all_ent = []
                for cu in range(NC):
                    adds_c = 0; rnds_c = 0; cap_c = 0; ent_max = 0; n = 0
                    for si in range(NS):
                        fl, adds, rnd, ent, us, cap, kr = struct.unpack_from('<B6I', raw, idx * 25); idx += 1
                        assert fl == 3 and us == 0
                        adds_c += adds; rnds_c += rnd; cap_c += cap; ent_max = max(ent_max, ent); n += 1
                        all_adds.append(adds); all_rnd.append(rnd); all_ent.append(ent)
                    D_c = rnds_c / float(NS) - T0[cu] / w
                    per_curve.append(dict(cu=cu, D=D_c, mean_adds=adds_c / float(NS), mean_rounds=rnds_c / float(NS),
                                          capped=cap_c, adds=adds_c, mean_entries=sum(1 for _ in []) or 0, max_entries=ent_max))
                    tot_cap += cap_c; tot_add += adds_c
                # compute mean entries per curve too (redo simple pass impossible; store from all? just per cell overall)
                cells.append(dict(J=J, cap=capm, DB=db, w=w,
                                  mean_adds=sum(all_adds) / float(len(all_adds)),
                                  mean_rounds=sum(all_rnd) / float(len(all_rnd)),
                                  mean_entries=sum(all_ent) / float(len(all_ent)),
                                  peak_entries=max(all_ent),
                                  total_capped=tot_cap, total_adds=tot_add, rcell=tot_cap / float(tot_add),
                                  per_curve=per_curve))
assert idx == 9600
# remove placeholder field
for c in cells:
    for pc in c['per_curve']:
        pc.pop('mean_entries', None)
json.dump(dict(schema='t2089.armA/1', curves=CUR, cells=cells), open('armA_cells_2089.json', 'w'), separators=(',', ':'))
print('armA cells', len(cells), 'bytes', len(open('armA_cells_2089.json').read()))
# quick Arm A fits point estimates
def fit_alpha(cells_sub):
    # cells_sub: list of 24 cells for a combo
    D_by_w = {}
    for c in cells_sub:
        D_by_w.setdefault(c['w'], []).append(c)
    bs_free = []; bs_orig = []
    for w in WL:
        cs = sorted(D_by_w[w], key=lambda x: x['DB'])
        xs = [float(2 ** c['DB']) for c in cs]
        Ds = [sum(pc['D'] for pc in c['per_curve']) / 5.0 for c in cs]
        # free OLS
        n = 3; mx = sum(xs) / n; my = sum(Ds) / n
        b = sum((x - mx) * (y - my) for x, y in zip(xs, Ds)) / sum((x - mx) ** 2 for x in xs)
        a = my - b * mx
        bs_free.append(b)
        bs_orig.append(sum(x * y for x, y in zip(xs, Ds)) / sum(x * x for x in xs))
    lw = [math.log(w) for w in WL]; ml = sum(lw) / 4.0
    def alp(bs):
        den = sum((u - ml) ** 2 for u in lw)
        lb = [math.log(b) for b in bs]
        return 1.0 + sum((u - ml) * (v - sum(lb) / 4.0) for u, v in zip(lw, lb)) / den
    return alp(bs_free), alp(bs_orig)
combos = [(64, 2), (64, 4), (1024, 2), (1024, 4)]
alphas = {}
for (J, cap) in combos:
    sub = [c for c in cells if c['J'] == J and c['cap'] == cap]
    r = sum(c['total_capped'] for c in sub) / float(sum(c['total_adds'] for c in sub))
    af, ao = fit_alpha(sub)
    alphas[(J, cap)] = (af, ao, r)
    print('combo', (J, cap), 'alpha_free %.4f alpha_orig %.4f mean_rcell %.3e total_cap %d total_adds %d' % (af, ao, r, sum(c['total_capped'] for c in sub), sum(c['total_adds'] for c in sub)))
print('cap2 J64 vs J1024 rcell ratio', alphas[(64, 2)][2], alphas[(1024, 2)][2])
# regress alpha on r for free/origin
for form, k in [('free', 0), ('orig', 1)]:
    xs = [alphas[c][2] for c in combos]; ys = [alphas[c][k] for c in combos]
    mx = sum(xs) / 4; my = sum(ys) / 4
    b = sum((x - mx) * (y - my) for x, y in zip(xs, ys)) / sum((x - mx) ** 2 for x in xs)
    a = my - b * mx
    print(form, 'alpha vs mean_rcell slope %.3f intercept %.4f' % (b, a), 'resids', [round(y - (a + b * x), 4) for x, y in zip(xs, ys)])

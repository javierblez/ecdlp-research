import base64, zlib, lzma, struct, json, csv, io, os, math, collections, statistics, random, hashlib

HERE = os.path.dirname(os.path.abspath(__file__))
SHAS = {
    'data_pack_t2308.b85': '5e6abdcef53ba8e5acb748dded1ee989ff125681f0ba9414d77b82be7c7a8e1e',
    'data_pack_2289.b85': 'b3b7ecaa18d8b36d222a813c4a201e326e5acb96f801c7f21af194d2b4894526',
    'data_pack_t2311.b85': 'd8e6187a70423639619b6b44daafbdd24dd615f75d22fd16cd0c63552b6fedaf',
    'data_pack_2298.b64': 'bacc6843b6934bbfe0f72c9eabd50c1f94cf51be535bf3507ae68a444018e335',
    'rows2287.lzma.b85': '515190d522c231431fa94552b4c60a38bec2b1db98f0ec0f1f3b668168bba0b3',
    'specs2287.tsv.lzma.b85': '3deeb93e451f098fa30db6cf8c4dc23b5c503d76852283a64acce8385cc9358d',
}

def check_shas():
    for fn, sh in SHAS.items():
        assert hashlib.sha256(open(os.path.join(HERE, fn), 'rb').read()).hexdigest() == sh, fn

def dec_zlib(fn):
    b = b''.join(open(os.path.join(HERE, fn), 'rb').read().split())
    raw = zlib.decompress(base64.b85decode(b))
    assert len(raw) == 16000
    return [((raw[4*i] | (raw[4*i+1] << 8) | (raw[4*i+2] << 16)), raw[4*i+3]) for i in range(4000)]

def dec_2298():
    b = b''.join(open(os.path.join(HERE, 'data_pack_2298.b64'), 'rb').read().split())
    raw = lzma.decompress(base64.b85decode(b))
    assert len(raw) == 16008 and raw[:8] == b'T2298D1\0'
    return [((raw[8+4*i] | (raw[9+4*i] << 8) | (raw[10+4*i] << 16)), raw[11+4*i]) for i in range(4000)]

def build_tables():
    tables = []
    def add(pack, J, table, curve, rows):
        dr = []
        for l16, P in rows:
            if P >= 6 and J * l16 > 32_000_000:
                m = (P * l16 + 16_000_000 - 1) // 16_000_000
                dr.append(dict(l16=l16, P=P, m=m, state=10*P + m))
        ps = [r['P'] for r in dr]
        tables.append(dict(pack=pack, J=J, table=table, curve=curve, runs=len(rows), deep=dr, c=len(dr),
                           pure=bool(len(dr) >= 2 and all(p >= 7 for p in ps) and len(set(ps)) == 1)))
    p = dec_zlib('data_pack_t2308.b85')
    for si in range(200):
        add('S-02908_T-2308', 8, 6800+si, si // 10, p[si*20:(si+1)*20])
    p = dec_zlib('data_pack_2289.b85')
    for si in range(200):
        add('S-02878_T-2289', 8, 5040+si, si // 10, p[si*20:(si+1)*20])
    p = dec_zlib('data_pack_t2311.b85')
    for bi, (J, base) in enumerate([(64, 6040), (8, 6140)]):
        for si in range(100):
            off = bi*2000 + si*20
            add('S-02913_T-2311', J, base+si, si // 5, p[off:off+20])
    p = dec_2298()
    for bi, (J, base) in enumerate([(16, 5740), (32, 5840)]):
        for si in range(100):
            off = bi*2000 + si*20
            add('S-02895_T-2298', J, base+si, si // 5, p[off:off+20])
    rawb = open(os.path.join(HERE, 'rows2287.lzma.b85'), 'rb').read()
    raw = lzma.decompress(base64.b85decode(b''.join(rawb.split())))
    assert raw[:8] == b'T2287D1\0' and struct.unpack_from('<Q', raw, 8)[0] == 4800
    spb = open(os.path.join(HERE, 'specs2287.tsv.lzma.b85'), 'rb').read()
    specs = list(csv.DictReader(io.StringIO(lzma.decompress(base64.b85decode(b''.join(spb.split()))).decode())))
    assert len(specs) == 400
    byspec = collections.defaultdict(list)
    for i in range(4800):
        o = 16 + 14*i
        l16 = raw[o+6] | (raw[o+7] << 8) | (raw[o+8] << 16)
        P = raw[o+9]
        byspec[i // 12].append((l16, P))
    for si, sp in enumerate(specs):
        add('S-02912_T-2287', int(sp['J']), int(sp['table']), int(sp['curve']), byspec[si])
    return tables

def fisher_exact(a, b, c, d):
    n = a + b + c + d; r1 = a + b; c1 = a + c
    def pr(x):
        return math.comb(r1, x) * math.comb(n - r1, c1 - x) / math.comb(n, c1)
    p0 = pr(a); lo = max(0, c1 - (n - r1)); hi = min(r1, c1)
    one = sum(pr(x) for x in range(a, hi + 1))
    two = sum(pr(x) for x in range(lo, hi + 1) if pr(x) <= p0 * (1 + 1e-12))
    orr = (a * d) / (b * c) if b * c else None
    return one, two, orr

def main():
    check_shas()
    tables = build_tables()
    assert len(tables) == 1200
    assert sum(t['runs'] for t in tables) == 20800
    assert sum(t['c'] for t in tables) == 2716
    strata_expected = {
        ('S-02908_T-2308', 8): (200, 572, 19), ('S-02878_T-2289', 8): (200, 478, 21),
        ('S-02913_T-2311', 8): (100, 262, 11), ('S-02913_T-2311', 64): (100, 122, 0),
        ('S-02895_T-2298', 16): (100, 393, 4), ('S-02895_T-2298', 32): (100, 310, 1),
        ('S-02912_T-2287', 32): (200, 383, 2), ('S-02912_T-2287', 64): (200, 196, 2),
    }
    strata = {}
    for (pack, J), exp in strata_expected.items():
        seg = [t for t in tables if t['pack'] == pack and t['J'] == J]
        got = (len(seg), sum(t['c'] for t in seg), sum(t['pure'] for t in seg))
        assert got == exp, (pack, J, got, exp)
        strata[(pack, J)] = seg
    locks = sorted([t for t in tables if t['pure']], key=lambda t: (t['pack'], t['J'], t['table']))
    assert len(locks) == 60
    # count P by table (all rows same P in pure locks; check)
    n_p7 = sum(1 for t in locks if all(r['P'] == 7 for r in t['deep']))
    n_p8 = sum(1 for t in locks if all(r['P'] == 8 for r in t['deep']))
    assert n_p7 == 58 and n_p8 == 2
    cdist = collections.Counter(t['c'] for t in locks)
    assert dict(cdist) == {2:30, 3:12, 4:5, 5:6, 6:2, 7:1, 8:2, 10:1, 12:1}
    strict72 = sum(1 for t in locks if set(r['state'] for r in t['deep']) == {72})
    strict82 = sum(1 for t in locks if set(r['state'] for r in t['deep']) == {82})
    mixed5806 = [t for t in locks if set(r['state'] for r in t['deep']) == {71, 72}]
    assert strict72 == 57 and strict82 == 2 and len(mixed5806) == 1
    assert mixed5806[0]['pack'] == 'S-02895_T-2298' and mixed5806[0]['J'] == 16 and mixed5806[0]['table'] == 5806 and mixed5806[0]['c'] == 2
    contains_sink = sum(1 for t in locks if any(r['state'] in (72, 82) for r in t['deep']))
    assert contains_sink == 60
    listed = {81, 83, 102, 103}
    assert all(not any(r['state'] in listed for r in t['deep']) for t in locks)
    # verify T-2287 J32 locks 6137 c2 and 6155 c5 both state82
    l6137 = [t for t in locks if t['table'] == 6137 and t['J'] == 32][0]
    l6155 = [t for t in locks if t['table'] == 6155 and t['J'] == 32][0]
    assert l6137['c'] == 2 and l6155['c'] == 5 and set(r['state'] for r in l6137['deep']) == {82} and set(r['state'] for r in l6155['deep']) == {82}
    assert sum(1 for t in locks if t['c'] <= 4) == 47 and sum(1 for t in locks if t['c'] >= 5) == 13
    # multi-deep tables and state x c membership
    multi = [t for t in tables if t['c'] >= 2]
    low = [t for t in multi if t['c'] <= 4]
    state_order = [71, 72, 81, 82, 83, 102, 103]
    matrix = {}
    for st in state_order:
        rows = []
        for lo, hi in [(2,2),(3,3),(4,4),(5,999)]:
            rows.append(sum(1 for t in multi if lo <= t['c'] <= hi and any(r['state'] == st for r in t['deep'])))
        pure_cnt = sum(1 for t in multi if t['pure'] and any(r['state'] == st for r in t['deep']))
        tot = sum(1 for t in multi if any(r['state'] == st for r in t['deep']))
        matrix[str(st)] = rows + [pure_cnt, tot]
    expected_matrix = {
        '71': [1,0,0,1,1,2], '72': [42,28,23,80,58,173], '81': [1,1,1,2,0,5],
        '82': [5,10,5,12,2,32], '83': [1,4,4,20,0,29], '102': [0,0,1,4,0,5], '103': [0,0,2,7,0,9],
    }
    assert matrix == expected_matrix, matrix
    # low-c membership groups
    def group_info(states):
        den = [t for t in low if any(r['state'] in states for r in t['deep'])]
        num = [t for t in den if t['pure']]
        return len(num), len(den)
    p7m2_low = group_info({72}); p8m2_low = group_info({82}); ns_low = group_info(listed)
    assert p7m2_low == (46, 93) and p8m2_low == (1, 20) and ns_low == (0, 15)
    comp = {str(st): group_info({st}) for st in (81, 83, 102, 103)}
    assert comp == {'81': (0,3), '83': (0,9), '102': (0,1), '103': (0,2)}, comp
    # Fisher tests
    f_p7_p8 = fisher_exact(46, 93-46, 1, 20-1)
    f_p7_ns = fisher_exact(46, 93-46, 0, 15)
    f_p8_ns = fisher_exact(1, 20-1, 0, 15)
    # Permutation tests: shuffle pure labels across union of relevant low-c tables, preserve memberships
    pure_set = {id(t) for t in low if t['pure']}
    def membership_set(states):
        return [t for t in low if any(r['state'] in states for r in t['deep'])]
    def perm_test(statesA, statesB, reps=5000, seed=20261220):
        A = membership_set(statesA); B = membership_set(statesB)
        union = {id(t): t for t in A+B}
        ul = list(union.values())
        # preserve outcomes per table by identity
        out = {id(t): (1 if t['pure'] else 0) for t in ul}
        memA = {id(t) for t in A}; memB = {id(t) for t in B}
        obs = sum(out[i] for i in memA) / len(memA) - sum(out[i] for i in memB) / len(memB)
        ids = list(union.keys())
        vals = [out[i] for i in ids]
        rng = random.Random(seed)
        hits = 0
        for _ in range(reps):
            rng.shuffle(vals)
            mp = {ids[j]: vals[j] for j in range(len(ids))}
            st = sum(mp[i] for i in memA) / len(memA) - sum(mp[i] for i in memB) / len(memB)
            if st >= obs - 1e-15:
                hits += 1
        return obs, (hits + 1) / (reps + 1)
    perm_p7_p8 = perm_test({72}, {82})
    perm_p7_ns = perm_test({72}, listed)
    # Table bootstrap for low-c probabilities
    def table_boot(num, den, B=2000, seed=20261220):
        outcomes = [1.0] * num + [0.0] * (den - num)
        rng = random.Random(seed)
        vals = []
        for _ in range(B):
            s = 0.0
            for _ in range(den):
                s += outcomes[rng.randrange(den)]
            vals.append(s / den)
        vals.sort()
        return [round(vals[int(.025*B)], 4), round(vals[int(.975*B)], 4)]
    tb_p7 = table_boot(*p7m2_low)
    tb_p8 = table_boot(*p8m2_low)
    # Curve-cluster bootstrap per stratum (20 curves resampled within each stratum), B=2000 seed=20261220
    # Precompute per (stratum,curve,group) [num,den]
    group_defs = {'p7m2': {72}, 'p8m2': {82}, 'ns': listed}
    strata_keys = sorted(strata.keys())
    curve_cache = {}
    for gname, states in group_defs.items():
        d = {}
        for sk in strata_keys:
            seg = strata[sk]
            for c in range(20):
                ts = [t for t in seg if t['curve'] == c and t['c'] >= 2 and t['c'] <= 4 and any(r['state'] in states for r in t['deep'])]
                d[(sk, c)] = (sum(1 for t in ts if t['pure']), len(ts))
        curve_cache[gname] = d
    def curve_boot(gname, B=2000, seed=20261220):
        d = curve_cache[gname]
        rng = random.Random(seed)
        vals = []
        for _ in range(B):
            num = 0; den = 0
            for sk in strata_keys:
                for _ in range(20):
                    c = rng.randrange(20)
                    n, dn = d[(sk, c)]
                    num += n; den += dn
            if den > 0:
                vals.append(num / den)
        vals.sort(); m = len(vals)
        return [round(vals[int(.025*m)], 4), round(vals[int(.975*m)], 4)], m
    cb_p7, cb_p7n = curve_boot('p7m2')
    cb_p8, cb_p8n = curve_boot('p8m2')
    cb_ns, cb_nsn = curve_boot('ns')
    # disjoint-only sensitivity
    ns_states = listed
    def has(t, states): return any(r['state'] in states for r in t['deep'])
    overlap = collections.Counter()
    for t in low:
        a = has(t,{72}); b = has(t,{82}); c = has(t,ns_states)
        if a and b: overlap['p7_p8'] += 1
        if a and c: overlap['p7_ns'] += 1
        if b and c: overlap['p8_ns'] += 1
    dis_p7 = [t for t in low if has(t,{72}) and not has(t,{82}) and not has(t,ns_states)]
    dis_p8 = [t for t in low if has(t,{82}) and not has(t,{72}) and not has(t,ns_states)]
    dis_ns = [t for t in low if has(t,ns_states) and not has(t,{72}) and not has(t,{82})]
    dis_rates = {'p7': [sum(t['pure'] for t in dis_p7), len(dis_p7)],
                 'p8': [sum(t['pure'] for t in dis_p8), len(dis_p8)],
                 'ns': [sum(t['pure'] for t in dis_ns), len(dis_ns)]}
    # pre-registered H
    h_ok = (n_p7 == 58 and n_p8 == 2 and contains_sink == 60 and all(not any(r['state'] in listed for r in t['deep']) for t in locks)
            and p7m2_low == (46,93) and p8m2_low == (1,20) and ns_low == (0,15)
            and sum(1 for t in locks if t['c'] <= 4) == 47 and sum(1 for t in locks if t['c'] >= 5) == 13)
    out = {
        'task': 'T-2341',
        'shas_ok': True,
        'grid': {'tables': 1200, 'runs': 20800, 'deep': 2716, 'multi': len(multi), 'low_c': len(low)},
        'strata': {f'{p}:{j}': list(v) for (p, j), v in strata_expected.items()},
        'locks': {'total': 60, 'P7': 58, 'P8': 2, 'strict_P7m2': 57, 'strict_P8m2': 2,
                  'mixed_P7m1_P7m2': 1, 'membership_P7m2_or_P8m2': 60, 'listed_state_hits': 0,
                  'c_dist': {str(k): v for k, v in sorted(cdist.items())}, 'c2_4': 47, 'c5plus': 13,
                  'c2_4_share': round(47/60, 4), 'c5plus_share': round(13/60, 4)},
        'state_x_c': matrix,
        'low_c': {'P7m2': list(p7m2_low), 'P8m2': list(p8m2_low), 'nonsink_union': list(ns_low),
                  'components': comp,
                  'prob_P7m2': round(46/93, 6), 'prob_P8m2': round(1/20, 6)},
        'tests': {'fisher_P7m2_vs_P8m2': {'one': f_p7_p8[0], 'two': f_p7_p8[1], 'OR': f_p7_p8[2]},
                  'fisher_P7m2_vs_nonsink': {'one': f_p7_ns[0], 'two': f_p7_ns[1], 'OR': None},
                  'fisher_P8m2_vs_nonsink': {'one': f_p8_ns[0], 'two': f_p8_ns[1], 'OR': None},
                  'perm_P7m2_vs_P8m2': {'obs_diff': perm_p7_p8[0], 'p1s': perm_p7_p8[1]},
                  'perm_P7m2_vs_nonsink': {'obs_diff': perm_p7_ns[0], 'p1s': perm_p7_ns[1]}},
        'boot': {'table_P7m2': tb_p7, 'table_P8m2': tb_p8, 'curve_P7m2': cb_p7, 'curve_P7m2_n': cb_p7n,
                 'curve_P8m2': cb_p8, 'curve_P8m2_n': cb_p8n, 'curve_nonsink': cb_ns, 'curve_nonsink_n': cb_nsn,
                 'B': 2000, 'seed': 20261220},
        'disjoint_sensitivity': {'overlap': dict(overlap), 'rates': dis_rates},
        'H_verdict': 'supports' if h_ok else 'mismatch',
    }
    print(json.dumps(out, sort_keys=True, separators=(',', ':')))

if __name__ == '__main__':
    main()

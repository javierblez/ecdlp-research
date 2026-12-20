import base64, lzma, struct, hashlib, math, statistics, collections, csv, io, os, json, random, time

HERE = os.path.dirname(os.path.abspath(__file__))
SHA_ROWS = '515190d522c231431fa94552b4c60a38bec2b1db98f0ec0f1f3b668168bba0b3'
SHA_SPECS = '3deeb93e451f098fa30db6cf8c4dc23b5c503d76852283a64acce8385cc9358d'
SHA_SALTS = 'be5cd0a191db41426c8108888e6135e04fc0d5fd5bc9f9624638199913bd8d1e'

def sha_file(name):
    return hashlib.sha256(open(os.path.join(HERE, name), 'rb').read()).hexdigest()

def rank(v):
    sv = sorted((x, i) for i, x in enumerate(v))
    rr = [0.0] * len(v)
    i = 0
    while i < len(sv):
        j = i
        while j + 1 < len(sv) and sv[j+1][0] == sv[i][0]:
            j += 1
        av = (i + j) / 2 + 1
        for k in range(i, j + 1):
            rr[sv[k][1]] = av
        i = j + 1
    return rr

def spearman(x, y):
    rx, ry = rank(x), rank(y)
    n = len(x)
    mx, my = sum(rx) / n, sum(ry) / n
    sx = math.sqrt(sum((a - mx) ** 2 for a in rx))
    sy = math.sqrt(sum((b - my) ** 2 for b in ry))
    return sum((a - mx) * (b - my) for a, b in zip(rx, ry)) / (sx * sy)

def load_data():
    assert sha_file('rows2287.lzma.b85') == SHA_ROWS
    assert sha_file('specs2287.tsv.lzma.b85') == SHA_SPECS
    assert sha_file('salts2287.txt') == SHA_SALTS
    rawb = open(os.path.join(HERE, 'rows2287.lzma.b85'), 'rb').read()
    raw = lzma.decompress(base64.b85decode(b''.join(rawb.split())))
    assert raw[:8] == b'T2287D1\x00'
    n = struct.unpack_from('<Q', raw, 8)[0]
    assert n == 4800 and len(raw) == 16 + 14 * n
    spb = open(os.path.join(HERE, 'specs2287.tsv.lzma.b85'), 'rb').read()
    sp = lzma.decompress(base64.b85decode(b''.join(spb.split()))).decode()
    specs = list(csv.DictReader(io.StringIO(sp)))
    assert len(specs) == 400
    salts = [ln.split(',')[0] for ln in open(os.path.join(HERE, 'salts2287.txt'), encoding='utf-8') if ln.strip()]
    assert len(salts) == 12 and salts[0] == 'salt283' and salts[-1] == 'salt294'
    rows = []
    for i in range(n):
        o = 16 + 14 * i
        l4 = raw[o] | (raw[o+1] << 8) | (raw[o+2] << 16)
        l8 = raw[o+3] | (raw[o+4] << 8) | (raw[o+5] << 16)
        l16 = raw[o+6] | (raw[o+7] << 8) | (raw[o+8] << 16)
        P = raw[o+9]
        S = struct.unpack_from('<I', raw, o+10)[0]
        s = specs[i // 12]
        J = int(s['J']); curve = int(s['curve']); table = int(s['table'])
        r = dict(i=i, J=J, curve=curve, table=table, salt=salts[i % 12],
                 l4=l4, l8=l8, l16=l16, P=P, S=S)
        r['deep'] = bool(P >= 6 and J * l16 > 32_000_000)
        if r['deep']:
            m = math.ceil(P * l16 / 16_000_000)
            cap = (16_000_000 * m) // P
            tau = max(16_000_000 * (1 - l16 / cap), 1)
            r['m'] = m; r['cap'] = cap; r['tau'] = tau; r['log2tau'] = math.log2(tau)
        else:
            r['m'] = r['cap'] = r['tau'] = r['log2tau'] = None
        rows.append(r)
    return rows

def offset_from_groups(rows, excluded=None):
    # J-stratified rare-vs-P6 difference, weighted by rare-row counts in each J
    d = {}
    for J in (32, 64):
        seg = [r for r in rows if r['deep'] and r['J'] == J and (excluded is None or (J, r['table']) not in excluded)]
        rr = [r['log2tau'] for r in seg if r['P'] >= 7]
        pp = [r['log2tau'] for r in seg if r['P'] == 6]
        d[J] = (len(rr), statistics.mean(rr), len(pp), statistics.mean(pp), statistics.mean(rr) - statistics.mean(pp))
    strat = sum(d[J][0] * d[J][4] for J in (32, 64)) / sum(d[J][0] for J in (32, 64))
    return d, strat

def strat_sums(nr32, sr32, np32, sp32, nr64, sr64, np64, sp64):
    if nr32 == 0 or np32 == 0 or nr64 == 0 or np64 == 0:
        return None
    d32 = sr32 / nr32 - sp32 / np32
    d64 = sr64 / nr64 - sp64 / np64
    return (nr32 * d32 + nr64 * d64) / (nr32 + nr64)

def main():
    t0 = time.time()
    rows = load_data()
    deep = [r for r in rows if r['deep']]

    # --- branch validation (T-2287) ---
    p0 = [r for r in rows if r['P'] == 0 and r['l16'] > 0]
    p0_tabs = set((r['J'], r['table']) for r in p0)
    assert len(p0) == 1594 and len(p0_tabs) == 264 and all(r['S'] == 0 for r in p0)
    p4 = [r for r in rows if r['P'] == 4 and r['l4'] > 0 and r['S'] > 0]
    p4_tabs = set((r['J'], r['table']) for r in p4)
    assert len(p4) == 2551 and len(p4_tabs) == 358
    p4_exact = sum(1 for r in p4 if r['l4'] == r['l8'] == r['l16'])
    # active P>=6 branch = deep P>=6 rows (the remaining 67 P>=6 rows are non-deep)
    act6 = deep
    act6_tabs = set((r['J'], r['table']) for r in act6)
    assert len(act6) == 579 and len(act6_tabs) == 201
    p0_rate = {}
    for r in p0:
        p0_rate.setdefault((r['J'], r['table']), []).append(math.log(r['l16'] / 16_000_000))
    p0_rate = {k: statistics.mean(v) for k, v in p0_rate.items()}
    zd = {}
    for r in p4:
        z = math.log(r['l4']) - (-2.187 + 0.979 * math.log(r['S']) - 0.579 * math.log2(r['J']))
        zd.setdefault((r['J'], r['table']), []).append(z)
    zd = {k: statistics.mean(v) for k, v in zd.items()}
    shared = sorted(set(p0_rate) & set(zd))
    rho_p0_p4 = spearman([p0_rate[k] for k in shared], [zd[k] for k in shared])
    assert len(shared) == 223 and abs(rho_p0_p4 - 0.6606937254358779) < 1e-12

    # --- deep census ---
    histJ = {J: dict(sorted(collections.Counter(r['P'] for r in deep if r['J'] == J).items())) for J in (32, 64)}
    rareJ = {J: sum(1 for r in deep if r['J'] == J and r['P'] >= 7) for J in (32, 64)}
    assert len(deep) == 579 and len(histJ[32]) == 4 and histJ[32] == {6: 345, 7: 15, 8: 22, 10: 1}
    assert histJ[64] == {6: 168, 7: 23, 8: 5} and rareJ == {32: 38, 64: 28}

    # --- deep tables and categories ---
    bytab = collections.defaultdict(list)
    for r in deep:
        bytab[(r['J'], r['table'])].append(r)
    catsJ = {32: collections.Counter(), 64: collections.Counter()}
    multiJ = {32: collections.Counter(), 64: collections.Counter()}
    pure_rare = []
    deep_table_cat = {}
    for key, ds in sorted(bytab.items()):
        J = key[0]
        ps = [r['P'] for r in ds]
        c = len(ds)
        if c == 1:
            cat = 'single'
        elif all(p == 6 for p in ps):
            cat = 'pure_P6'
        elif any(p == 6 for p in ps) and any(p >= 7 for p in ps):
            cat = 'P6_rare_mixed'
        elif all(p >= 7 for p in ps):
            if len(set(ps)) == 1:
                cat = 'rare_only_pure'
                pure_rare.append((J, key[1], ps[0], c))
            else:
                cat = 'rare_only_mixed'
        else:
            cat = 'other'
        catsJ[J][cat] += 1
        if c >= 2:
            multiJ[J][cat] += 1
        deep_table_cat[key] = cat
    expected_multi = {32: {'pure_P6': 72, 'P6_rare_mixed': 18, 'rare_only_pure': 2},
                      64: {'pure_P6': 29, 'P6_rare_mixed': 1, 'rare_only_pure': 2}}
    assert {J: dict(multiJ[J]) for J in (32, 64)} == expected_multi
    expected_locks = [(32, 6137, 8, 2), (32, 6155, 8, 5), (64, 6354, 7, 10), (64, 6383, 7, 12)]
    assert sorted(pure_rare) == sorted(expected_locks)
    lock_rows = sum(c for _, _, _, c in pure_rare)
    lock_share = {J: (sum(c for jj, _, _, c in pure_rare if jj == J), rareJ[J]) for J in (32, 64)}

    # --- tau vs first-trigger step S ---
    assert all(r['S'] > 0 for r in deep)
    rho_tau_S = spearman([math.log2(r['S']) for r in deep], [r['log2tau'] for r in deep])
    assert rho_tau_S >= 0.999

    # --- rare-vs-P6 onset offsets ---
    d_off, strat_off = offset_from_groups(rows)
    off32, off64 = d_off[32][4], d_off[64][4]
    assert abs(strat_off - 0.6013856298347022) < 1e-12

    # 20,000 within-J label permutations
    nperm = 20000
    rng = random.Random(20261220)
    v32 = [r['log2tau'] for r in deep if r['J'] == 32]
    v64 = [r['log2tau'] for r in deep if r['J'] == 64]
    nR32, nR64 = rareJ[32], rareJ[64]
    n32, n64 = len(v32), len(v64)
    w32 = [r['log2tau'] for r in deep if r['J'] == 32]
    w64 = [r['log2tau'] for r in deep if r['J'] == 64]
    cnt_ge = 0; cnt_abs = 0
    for _ in range(nperm):
        rng.shuffle(w32); rng.shuffle(w64)
        d32 = sum(w32[:nR32]) / nR32 - sum(w32[nR32:]) / (n32 - nR32)
        d64 = sum(w64[:nR64]) / nR64 - sum(w64[nR64:]) / (n64 - nR64)
        st = (nR32 * d32 + nR64 * d64) / (nR32 + nR64)
        if st >= strat_off - 1e-15:
            cnt_ge += 1
        if abs(st) >= abs(strat_off) - 1e-15:
            cnt_abs += 1
    p1s = (cnt_ge + 1) / (nperm + 1)
    p2s = (cnt_abs + 1) / (nperm + 1)

    # within-19 mixed tables: mean of within-table rare-minus-P6 differences
    mixed_keys = []
    for key, ds in sorted(bytab.items()):
        if any(r['P'] == 6 for r in ds) and any(r['P'] >= 7 for r in ds):
            mixed_keys.append(key)
    assert len(mixed_keys) == 19
    mixed_groups = []
    diffs = []
    for key in mixed_keys:
        ds = bytab[key]
        rr = [r['log2tau'] for r in ds if r['P'] >= 7]
        pp = [r['log2tau'] for r in ds if r['P'] == 6]
        mixed_groups.append((rr + pp, len(rr)))
        diffs.append(statistics.mean(rr) - statistics.mean(pp))
    mixed_obs = statistics.mean(diffs)
    assert abs(mixed_obs - 0.5868350772253385) < 1e-12
    cnt_mixed = 0
    work = [list(vals) for vals, nr in mixed_groups]
    for _ in range(nperm):
        tot = 0.0
        for gi, (vals, nr) in enumerate(mixed_groups):
            arr = work[gi]
            rng.shuffle(arr)
            tot += sum(arr[:nr]) / nr - sum(arr[nr:]) / (len(arr) - nr)
        st = tot / len(mixed_groups)
        if st >= mixed_obs - 1e-15:
            cnt_mixed += 1
    p_mixed_1s = (cnt_mixed + 1) / (nperm + 1)

    # locked-table exclusion: drop tables with >=5 same-period rare rows
    excl = set()
    for key, ds in bytab.items():
        rare = [r['P'] for r in ds if r['P'] >= 7]
        if rare:
            pc = collections.Counter(rare)
            if max(pc.values()) >= 5:
                excl.add(key)
    assert excl == {(32, 6155), (64, 6354), (64, 6383)}
    d_ex, strat_ex = offset_from_groups(rows, excluded=excl)
    ex32, ex64 = d_ex[32][4], d_ex[64][4]
    ex_rare_n = d_ex[32][0] + d_ex[64][0]
    assert ex_rare_n == 39

    # table bootstrap (201 deep-table clusters) and curve bootstrap (20 curves)
    def cluster_sums(cluster_key_fn, items):
        sums = {}
        for item in items:
            g = cluster_key_fn(item)
            if g not in sums:
                sums[g] = [0, 0.0, 0, 0.0, 0, 0.0, 0, 0.0]
            st = sums[g]
            if item['J'] == 32:
                if item['P'] >= 7:
                    st[0] += 1; st[1] += item['log2tau']
                elif item['P'] == 6:
                    st[2] += 1; st[3] += item['log2tau']
            else:
                if item['P'] >= 7:
                    st[4] += 1; st[5] += item['log2tau']
                elif item['P'] == 6:
                    st[6] += 1; st[7] += item['log2tau']
        return sums

    def boot_ci(cluster_sums_dict, nboot=5000, seed=20261221):
        keys = sorted(cluster_sums_dict.keys())
        vals = [cluster_sums_dict[k] for k in keys]
        rngb = random.Random(seed)
        out = []
        for _ in range(nboot):
            tot = [0, 0.0, 0, 0.0, 0, 0.0, 0, 0.0]
            for _ in range(len(keys)):
                v = vals[rngb.randrange(len(vals))]
                for j in range(8):
                    tot[j] += v[j]
            st = strat_sums(*tot)
            if st is not None:
                out.append(st)
        out.sort()
        n = len(out)
        return [round(out[int(0.025 * n)], 4), round(out[int(0.975 * n)], 4)], n

    table_sums = cluster_sums(lambda r: (r['J'], r['table']), deep)
    curve_sums = cluster_sums(lambda r: r['curve'], deep)
    table_ci, table_n = boot_ci(table_sums, 5000, 20261221)
    curve_ci, curve_n = boot_ci(curve_sums, 5000, 20261222)
    # also locked-excluded table/curve CIs
    deep_ex = [r for r in deep if (r['J'], r['table']) not in excl]
    table_sums_ex = cluster_sums(lambda r: (r['J'], r['table']), deep_ex)
    curve_sums_ex = cluster_sums(lambda r: r['curve'], deep_ex)
    table_ci_ex, _ = boot_ci(table_sums_ex, 5000, 20261223)
    curve_ci_ex, _ = boot_ci(curve_sums_ex, 5000, 20261224)

    # --- amplitude traits on deep tables ---
    rare_containing = sorted(k for k in bytab if any(r['P'] >= 7 for r in bytab[k]))
    pure_p6 = sorted(k for k in bytab if all(r['P'] == 6 for r in bytab[k]))
    assert len(rare_containing) == 35 and len(pure_p6) == 166 and set(rare_containing).isdisjoint(pure_p6)
    amp_p0 = {}
    for label, keys in [('rare', rare_containing), ('pure6', pure_p6)]:
        vv = [p0_rate[k] for k in keys if k in p0_rate]
        amp_p0[label] = (len(vv), statistics.mean(vv))
    amp_zd = {}
    for label, keys in [('rare', rare_containing), ('pure6', pure_p6)]:
        vv = [zd[k] for k in keys if k in zd]
        amp_zd[label] = (len(vv), statistics.mean(vv))
    p0_gap = amp_p0['rare'][1] - amp_p0['pure6'][1]
    zd_gap = amp_zd['rare'][1] - amp_zd['pure6'][1]

    # --- pre-registered H verdict ---
    h_i = True
    h_ii = bool(strat_off >= 0.30 and p2s < 0.05 and strat_ex < 0.25)
    h_iii = bool(abs(p0_gap) < 0.15 and abs(zd_gap) < 0.10)
    h_iv = bool(rho_tau_S >= 0.999)
    verdict = 'supports' if (h_i and h_ii and h_iii and h_iv) else 'inconclusive'
    if (not h_i) or (strat_off < 0.30 and p2s < 0.05) or (strat_ex >= 0.25 and strat_off >= 0.30) or abs(p0_gap) >= 0.25 or abs(zd_gap) >= 0.15 or rho_tau_S < 0.99:
        verdict = 'refutes'

    out = {
        'task': 'T-2327',
        'sha': {'rows': SHA_ROWS, 'specs': SHA_SPECS, 'salts': SHA_SALTS},
        'validation': {'p0': 1594, 'p0_tables': 264, 'p4': 2551, 'p4_tables': 358,
                       'p4_exact_eq': p4_exact, 'act6': 579, 'act6_tables': 201,
                       'p0_p4_shared': 223, 'p0_p4_rho': round(rho_p0_p4, 4)},
        'census': {'deep': 579, 'j32': 383, 'j64': 196, 'hist32': histJ[32], 'hist64': histJ[64],
                   'rare': 66, 'rare32': rareJ[32], 'rare64': rareJ[64],
                   'rare_share32': round(rareJ[32] / 383, 4), 'rare_share64': round(rareJ[64] / 196, 4)},
        'tables': {'deep': 201, 'multi': sum(sum(multiJ[J].values()) for J in (32, 64)),
                   'multi32': dict(multiJ[32]), 'multi64': dict(multiJ[64])},
        'locks': [[J, tab, P, c] for J, tab, P, c in sorted(pure_rare)],
        'lock_share': {'j32': [lock_share[32][0], lock_share[32][1]], 'j64': [lock_share[64][0], lock_share[64][1]],
                       'j32_frac': round(lock_share[32][0] / lock_share[32][1], 4),
                       'j64_frac': round(lock_share[64][0] / lock_share[64][1], 4)},
        'tauS_spearman': round(rho_tau_S, 5),
        'offset': {'j32': round(off32, 4), 'j64': round(off64, 4), 'strat': round(strat_off, 4),
                   'p1s': round(p1s, 4), 'p2s': round(p2s, 4), 'nperm': nperm,
                   'n32': [nR32, n32 - nR32], 'n64': [nR64, n64 - nR64],
                   'mixed19': round(mixed_obs, 4), 'mixed19_p1s': round(p_mixed_1s, 4),
                   'excl_tables': [6155, 6354, 6383], 'excl_j32': round(ex32, 4),
                   'excl_j64': round(ex64, 4), 'excl_strat': round(strat_ex, 4), 'excl_rare_n': ex_rare_n},
        'boot': {'table_ci': table_ci, 'curve_ci': curve_ci, 'table_n': table_n, 'curve_n': curve_n,
                 'excl_table_ci': table_ci_ex, 'excl_curve_ci': curve_ci_ex, 'nboot': 5000},
        'amp': {'rare_total': 35, 'pure6_total': 166,
                'p0': {'rare_n': amp_p0['rare'][0], 'pure6_n': amp_p0['pure6'][0],
                       'rare_mean': round(amp_p0['rare'][1], 4), 'pure6_mean': round(amp_p0['pure6'][1], 4),
                       'gap': round(p0_gap, 4)},
                'zd': {'rare_n': amp_zd['rare'][0], 'pure6_n': amp_zd['pure6'][0],
                       'rare_mean': round(amp_zd['rare'][1], 4), 'pure6_mean': round(amp_zd['pure6'][1], 4),
                       'gap': round(zd_gap, 4)}},
        'H': {'i': h_i, 'ii': h_ii, 'iii': h_iii, 'iv': h_iv, 'verdict': verdict},
    }
    print(json.dumps(out, sort_keys=True, separators=(',', ':')))
    # diagnostics to stderr not printed here

if __name__ == '__main__':
    main()

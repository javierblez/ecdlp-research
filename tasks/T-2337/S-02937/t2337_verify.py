import json, hashlib, collections, math, os

HERE = os.path.dirname(os.path.abspath(__file__))
EXPECTED_SHA = 'c4e2344860e7448f7d5eb62a3008da9b0cc9f1f623dcda4c2dd74ba2fefc3275'

def is_prime(n):
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True

def main():
    p = os.path.join(HERE, 'rows.json')
    b = open(p, 'rb').read()
    assert hashlib.sha256(b).hexdigest() == EXPECTED_SHA
    data = json.loads(b.decode())
    assert data['task'] == 'T-2307' and data['cells'] == 3569 and len(data['rows']) == 3569
    keys = ['p', 'd', 'A', 'R', 'k', 'C', 'T', 'e', 'n6', 'n3', 'n2']
    recs = [dict(zip(keys, r)) for r in data['rows']]
    primes = sorted(set(r['p'] for r in recs))
    all_primes = [x for x in range(2001, 4001) if is_prime(x)]
    assert primes == all_primes and len(primes) == 247
    law_bad = cond_bad = T_bad = 0
    for r in recs:
        p_, A, k, C, T, R, e = r['p'], r['A'], r['k'], r['C'], r['T'], r['R'], r['e']
        cond2 = 1 if pow(2, A, p_) == ((-1) ** A) % p_ else 0
        if cond2 != C: cond_bad += 1
        if (1 if A % 3 == 0 else 0) != T: T_bad += 1
        if R != 3 * C + 2 * T + 6 * k or e != R - 2 * T or e != 3 * (C + 2 * k): law_bad += 1
    assert cond_bad == 0 and T_bad == 0 and law_bad == 0
    for r in recs:
        if r['C'] == 1: r['cls'] = 'forced'
        elif r['k'] >= 1: r['cls'] = 'free'
        else: r['cls'] = 'fail'
    c_d2 = collections.Counter(r['cls'] for r in recs)
    assert c_d2 == {'forced': 304, 'free': 1070, 'fail': 2195}
    A1 = [r for r in recs if r['A'] == 1]
    assert len(A1) == 247 and all(r['cls'] == 'fail' and r['d'] == r['p'] - 1 for r in A1)
    forced = [r for r in recs if r['cls'] == 'forced']
    free = [r for r in recs if r['cls'] == 'free']
    parity = [sum(r['A'] % 2 == 0 for r in forced), sum(r['A'] % 2 == 1 for r in forced)]
    assert parity == [203, 101]
    assert len(set(r['d'] for r in forced)) == 33 and min(r['d'] for r in forced) == 2 and max(r['d'] for r in forced) == 210
    assert min(r['A'] for r in forced) == 13 and max(r['A'] for r in forced) == 1973
    assert len(set(r['p'] for r in forced)) == 156
    maxdf = max(forced, key=lambda r: r['d'])
    forced_tail = [maxdf['d'], maxdf['p'], maxdf['A'], maxdf['R'], 2 * maxdf['T'], maxdf['e']]
    assert forced_tail == [210, 2731, 13, 3, 0, 3]
    maxdg = max(free, key=lambda r: r['d'])
    free_tail = [maxdg['d'], maxdg['p'], maxdg['A'], maxdg['R'], 2 * maxdg['T'], maxdg['e']]
    assert free_tail == [105, 3571, 34, 6, 0, 6]
    fe = [sum(r['e'] == e for r in forced) for e in range(3, 58, 6)]
    assert fe == [18, 18, 6, 5, 2, 10, 4, 5, 4, 7]
    assert sum(r['k'] == 0 for r in forced) == 18 and sum(r['k'] >= 1 for r in forced) == 286
    assert all(r['e'] % 6 == 3 for r in forced)
    assert all(r['e'] % 6 == 0 and r['e'] >= 6 and r['e'] == 6 * r['k'] for r in free)
    assert min(r['e'] for r in free) == 6 and max(r['e'] for r in free) == 996
    assert min(r['k'] for r in free) == 1 and max(r['k'] for r in free) == 166
    assert sum(r['e'] == 6 for r in free) == 206 and len(set(r['e'] for r in free)) == 137
    # d=1 cells (A=p-1, R=p-2, cond=1) synthesized from p; verify all identities
    d1 = []
    for p_ in primes:
        A = p_ - 1
        cond = 1 if pow(2, A, p_) == ((-1) ** A) % p_ else 0
        T = 1 if A % 3 == 0 else 0
        R = p_ - 2
        e = R - 2 * T
        num = e // 3 - cond
        assert e % 3 == 0 and num % 2 == 0
        N = num // 2
        assert cond == 1 and R == 3 * cond + 2 * T + 6 * N and e == 3 * (cond + 2 * N)
        d1.append(dict(p=p_, d=1, A=A, R=R, k=N, C=cond, T=T, e=e, cls='forced'))
    assert len(d1) == 247 and min(r['k'] for r in d1) == 333 and max(r['k'] for r in d1) == 664
    # A>=2 partition: d=1 cells + original rows with A>=2 (drop A=1 rows)
    part = d1 + [r for r in recs if r['A'] >= 2]
    assert len(part) == 3569
    c_part = collections.Counter(r['cls'] for r in part)
    assert c_part == {'forced': 551, 'free': 1070, 'fail': 1948}
    proper = [r for r in part if r['cls'] == 'forced' and r['A'] < r['p'] - 1]
    assert len(proper) == 304 and len(set(r['p'] for r in proper)) == 156
    byp = collections.defaultdict(list)
    for r in part:
        byp[r['p']].append(r)
    assert sorted(byp) == primes and all(len(byp[p_]) >= 1 for p_ in primes)
    hist = collections.Counter(sum(r['cls'] == 'forced' for r in byp[p_]) for p_ in primes)
    assert dict(hist) == {1: 91, 2: 104, 3: 12, 4: 26, 5: 1, 6: 5, 8: 4, 9: 1, 10: 2, 16: 1}
    top = sorted(((sum(r['cls'] == 'forced' for r in byp[p_]), p_) for p_ in primes), key=lambda x: (-x[0], x[1]))[:8]
    top = [[p_, n] for n, p_ in top]
    expected_top = [[2731, 16], [2113, 10], [2833, 10], [2089, 9], [2281, 8], [2857, 8], [2971, 8], [3331, 8]]
    assert top == expected_top
    mins = {}
    for p_ in primes:
        exc = [r for r in byp[p_] if r['cls'] in ('forced', 'free')]
        mins[p_] = min(exc, key=lambda r: (r['A'], r['d']))
    n_min_f = sum(r['cls'] == 'forced' for r in mins.values())
    n_min_g = sum(r['cls'] == 'free' for r in mins.values())
    assert n_min_f == 32 and n_min_g == 215
    assert all(r['A'] < r['p'] - 1 for r in mins.values() if r['cls'] == 'forced')
    min_forced_primes = sorted(p_ for p_, r in mins.items() if r['cls'] == 'forced')
    out = {
        'task': 'T-2337',
        'rows_sha256': EXPECTED_SHA,
        'checks': {'cells': 3569, 'primes': 247, 'p_min': 2003, 'p_max': 3989,
                   'all_primes_2001_4000': True, 'law_bad': 0, 'cond_bad': 0, 'T_bad': 0},
        'd2_to_pm1': {'cells': 3569, 'forced': 304, 'free': 1070, 'fail': 2195},
        'A1': {'cells': 247, 'fail': 247},
        'forced': {'parity_even_odd': parity, 'distinct_d': 33, 'd_min': 2, 'd_max': 210,
                   'A_min': 13, 'A_max': 1973, 'distinct_primes': 156,
                   'tail_d_p_A_R_t_e': forced_tail, 'e_counts_3_to_57': fe, 'N0': 18, 'Npos': 286},
        'free': {'tail_d_p_A_R_t_e': free_tail, 'e_min': 6, 'e_max': 996, 'N_min': 1, 'N_max': 166,
                 'e6': 206, 'distinct_e': 137},
        'd1': {'cells': 247, 'forced': 247, 'R_eq_pminus2': True, 'cond_all1': True, 'N_min': 333, 'N_max': 664},
        'A_ge2_partition': {'cells': 3569, 'forced': 551, 'free': 1070, 'fail': 1948, 'exceptions': 1621,
                             'proper_forced': 304, 'proper_primes': 156, 'no_proper_primes': 91},
        'per_prime_forced_hist': {str(k): v for k, v in sorted(hist.items())},
        'top_forced_primes': top,
        'minimal_exception': {'forced': 32, 'free': 215, 'forced_all_proper': True,
                              'forced_primes': min_forced_primes},
        'verdict': 'supports',
    }
    print(json.dumps(out, sort_keys=True, separators=(',', ':')))

if __name__ == '__main__':
    main()

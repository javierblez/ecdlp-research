#!/usr/bin/env python3
"""T-10415: Window placement control for alpha=2.0 interval relation excess.

For the six T-10382 deterministic curves E/F_p: y^2=x^3+x+b with
p in {2003,3001,4001,5003,6007,7001} and alpha=2.0 (k=floor(sqrt(2r))),
compare seven disjoint length-k contiguous x-windows (lowest, middle,
highest, and four seeded random windows) against the same C=30 seeded
random k-subsets (seed 20261230+p) using the canonical T-10382 exact
proper m=3 relation census, certificate checks, and F_r-rank.
"""
import json
import math
import random

TASK = 'T-10415'
PRIMES = [2003, 3001, 4001, 5003, 6007, 7001]
C = 30
SEED_BASE = 20261230
WINDOW_SEED_OFFSET = 7777
EPS = 1e-9


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(n, p):
    n %= p
    if n == 0:
        return 0
    return 1 if pow(n, (p - 1) // 2, p) == 1 else -1


def sqrt_mod_p(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while legendre(z, p) != -1:
        z += 1
    c = pow(z, q, p)
    x = pow(n, (q + 1) // 2, p)
    t = pow(n, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        x = x * b % p
        bb = b * b % p
        t = t * bb % p
        c = bb
        m = i
    return x


def count_points(p, a, b):
    n = 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        ls = legendre(rhs, p)
        if ls == 0:
            n += 1
        elif ls == 1:
            n += 2
    return n


def select_curve(p):
    a = 1
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = count_points(p, a, b)
            if r != p and is_prime(r):
                return a, b, r
        b += 1


def make_inv_table(p):
    inv = [0] * p
    inv[1] = 1
    for i in range(2, p):
        inv[i] = (p - (p // i) * inv[p % i] % p) % p
    return inv


def ec_add(P, Q, p, a, inv):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv[(2 * y1) % p] % p
    else:
        lam = (y2 - y1) * inv[(x2 - x1) % p] % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a, inv):
    R = None
    B = P
    while k:
        if k & 1:
            R = ec_add(R, B, p, a, inv)
        B = ec_add(B, B, p, a, inv)
        k >>= 1
    return R


def semaev_s3(xi, xj, xl, p, a, b):
    xi_xj = xi * xj % p
    t1 = (xi - xj) % p
    t1 = t1 * t1 % p * (xl * xl % p) % p
    mid = ((xi + xj) % p * ((xi_xj + a) % p) + 2 * b) % p
    t2 = 2 * mid % p * xl % p
    t3 = (xi_xj - a) % p
    t3 = t3 * t3 % p
    t4 = 4 * b % p * ((xi + xj) % p) % p
    return (t1 - t2 + t3 - t4) % p


def rank_sparse(rows, k, r):
    basis = {}
    rank = 0
    for entries in rows:
        v = {}
        for c, val in entries:
            nv = (v.get(c, 0) + val) % r
            if nv:
                v[c] = nv
            elif c in v:
                del v[c]
        while v:
            col = min(v)
            b = basis.get(col)
            if b is None:
                inv = pow(v[col], r - 2, r)
                basis[col] = {c: (val * inv) % r for c, val in v.items()}
                rank += 1
                break
            f = v[col]
            for c, bv in b.items():
                nv = (v.get(c, 0) - f * bv) % r
                if nv:
                    v[c] = nv
                else:
                    v.pop(c, None)
        if rank == k:
            break
    return rank


def rank_dense(rows, k, r):
    mat = [[0] * k for _ in rows]
    for idx, entries in enumerate(rows):
        for c, val in entries:
            mat[idx][c] = (mat[idx][c] + val) % r
    rank = 0
    nrows = len(mat)
    for col in range(k):
        pivot = None
        for rr in range(rank, nrows):
            if mat[rr][col] % r:
                pivot = rr
                break
        if pivot is None:
            continue
        mat[rank], mat[pivot] = mat[pivot], mat[rank]
        inv = pow(mat[rank][col], r - 2, r)
        prow = mat[rank]
        for c in range(col, k):
            prow[c] = prow[c] * inv % r
        for rr in range(rank + 1, nrows):
            f = mat[rr][col]
            if f:
                rw = mat[rr]
                for c in range(col, k):
                    rw[c] = (rw[c] - f * prow[c]) % r
        rank += 1
        if rank == k:
            break
    return rank


def analyze_base(xs, ns, p, a, b, r, do_brute=False, do_dense=False):
    k = len(xs)
    half = (r - 1) // 2
    pos = [-1] * (half + 1)
    for idx, n in enumerate(ns):
        pos[n] = idx
    rows = []
    triples_found = []
    s3_bad = 0
    kernel_bad = 0
    for i in range(k):
        ni = ns[i]
        xi = xs[i]
        for j in range(i + 1, k):
            nj = ns[j]
            xj = xs[j]
            for s in (1, -1):
                t = ni + nj if s == 1 else ni - nj
                t %= r
                if t == 0:
                    continue
                canon = t if t <= half else r - t
                l = pos[canon]
                if l <= j:
                    continue
                nl = ns[l]
                eps = -1 if t == nl else 1
                rows.append(((i, 1), (j, s % r), (l, eps % r)))
                triples_found.append((i, j, l))
                if semaev_s3(xi, xj, xs[l], p, a, b) != 0:
                    s3_bad += 1
                if (ni + s * nj + eps * nl) % r != 0:
                    kernel_bad += 1
    rk = rank_sparse(rows, k, r)
    dense_ok = None
    brute_ok = None
    if do_dense:
        dense_ok = (rank_dense(rows, k, r) == rk)
    if do_brute:
        brute = []
        for i in range(k):
            xi = xs[i]
            for j in range(i + 1, k):
                xj = xs[j]
                for l in range(j + 1, k):
                    if semaev_s3(xi, xj, xs[l], p, a, b) == 0:
                        brute.append((i, j, l))
        brute_ok = (sorted(triples_found) == sorted(brute))
    return {
        'R': len(rows),
        'rank': rk,
        's3_violations': s3_bad,
        'kernel_violations': kernel_bad,
        'dense_ok': dense_ok,
        'brute_ok': brute_ok,
    }


def sample_mean_sd(vals):
    m = sum(vals) / len(vals)
    var = sum((v - m) ** 2 for v in vals) / (len(vals) - 1)
    return m, math.sqrt(var)


def main():
    per_curve = []
    all_prime = True
    all_s3_zero = True
    all_kernel_zero = True
    all_rank_lt_k = True
    all_dense_ok = True
    all_brute_ok = True
    placement_names = ['lowest', 'middle', 'highest',
                       'window1', 'window2', 'window3', 'window4']

    for p in PRIMES:
        assert is_prime(p)
        a, b, r = select_curve(p)
        assert is_prime(r) and r != p
        inv = make_inv_table(p)
        G = None
        for x in range(p):
            rhs = (x * x % p * x + a * x + b) % p
            if rhs != 0 and legendre(rhs, p) == 1:
                G = (x, sqrt_mod_p(rhs, p))
                break
        assert G is not None
        assert ec_mul(r, G, p, a, inv) is None
        half = (r - 1) // 2
        xcoord = [None] * (half + 1)
        T = None
        for t in range(1, half + 1):
            T = ec_add(T, G, p, a, inv)
            xcoord[t] = T[0]
        assert len(set(xcoord[1:half + 1])) == half
        entries = [(xcoord[t], t) for t in range(1, half + 1)]
        entries.sort(key=lambda z: z[0])
        ordered_x = [z[0] for z in entries]
        ordered_n = [z[1] for z in entries]
        k = math.isqrt(2 * r)
        assert k <= half

        # C=30 seeded random k-subsets, exactly T-10382 convention.
        rng = random.Random(SEED_BASE + p)
        ctrl_R = []
        ctrl_rank = []
        ctrl_s3 = 0
        ctrl_ker = 0
        for c in range(C):
            idxs = sorted(rng.sample(range(half), k))
            xs_c = [ordered_x[idx] for idx in idxs]
            ns_c = [ordered_n[idx] for idx in idxs]
            res = analyze_base(xs_c, ns_c, p, a, b, r)
            ctrl_R.append(res['R'])
            ctrl_rank.append(res['rank'])
            ctrl_s3 += res['s3_violations']
            ctrl_ker += res['kernel_violations']
        mean_R, sd_R = sample_mean_sd(ctrl_R)
        mean_rank, sd_rank = sample_mean_sd(ctrl_rank)

        # Seven disjoint contiguous length-k x-windows.
        starts = {
            'lowest': 0,
            'middle': (half - k) // 2,
            'highest': half - k,
        }
        occupied = [(starts[name], starts[name] + k)
                    for name in ('lowest', 'middle', 'highest')]
        rng_win = random.Random(SEED_BASE + p + WINDOW_SEED_OFFSET)
        for wi in range(1, 5):
            name = f'window{wi}'
            tries = 0
            while True:
                st = rng_win.randrange(0, half - k + 1)
                tries += 1
                if all(st + k <= lo or st >= hi for lo, hi in occupied):
                    break
                if tries > 100000:
                    raise RuntimeError('cannot place disjoint window')
            starts[name] = st
            occupied.append((st, st + k))

        placements = {}
        for name in placement_names:
            st = starts[name]
            xs_w = ordered_x[st:st + k]
            ns_w = ordered_n[st:st + k]
            # Exact dense-rank cross-check on every window base.
            res = analyze_base(xs_w, ns_w, p, a, b, r,
                               do_dense=True, do_brute=True)
            z_R = (res['R'] - mean_R) / sd_R if sd_R else 0.0
            z_rank = (res['rank'] - mean_rank) / sd_rank if sd_rank else 0.0
            if res['s3_violations'] or ctrl_s3:
                all_s3_zero = False
            if res['kernel_violations'] or ctrl_ker:
                all_kernel_zero = False
            if res['rank'] > k - 1:
                all_rank_lt_k = False
            if res['dense_ok'] is False:
                all_dense_ok = False
            if res['brute_ok'] is False:
                all_brute_ok = False
            placements[name] = {
                'start': st,
                'R': res['R'],
                'rank': res['rank'],
                'z_R': z_R,
                'z_rank': z_rank,
                's3_violations': res['s3_violations'],
                'kernel_violations': res['kernel_violations'],
                'dense_ok': res['dense_ok'],
                'brute_ok': res['brute_ok'],
            }
        if not (is_prime(r) and r != p):
            all_prime = False
        per_curve.append({
            'p': p, 'b': b, 'r': r, 'k': k,
            'mean_R': mean_R, 'sd_R': sd_R,
            'mean_rank': mean_rank, 'sd_rank': sd_rank,
            'ctrl_s3_violations': ctrl_s3,
            'ctrl_kernel_violations': ctrl_ker,
            'placements': placements,
        })

    pooled_Z_R = {}
    pooled_Z_rank = {}
    max_abs_z_R = {}
    for name in placement_names:
        zs = [c['placements'][name]['z_R'] for c in per_curve]
        zrs = [c['placements'][name]['z_rank'] for c in per_curve]
        pooled_Z_R[name] = sum(zs) / math.sqrt(len(per_curve))
        pooled_Z_rank[name] = sum(zrs) / math.sqrt(len(per_curve))
        max_abs_z_R[name] = max(abs(z) for z in zs)
    above = [name for name in placement_names if pooled_Z_R[name] > 2.5]
    lowest_only_above = (above == ['lowest'])

    detail = {
        'task': TASK,
        'C': C,
        'placement_names': placement_names,
        'per_curve': per_curve,
        'pooled_Z_R': pooled_Z_R,
        'pooled_Z_rank': pooled_Z_rank,
        'max_abs_z_R': max_abs_z_R,
        'placements_pooled_Z_R_gt_2_5': above,
        'lowest_only_above_2_5': lowest_only_above,
    }
    print('DETAIL_JSON: ' + json.dumps(detail, sort_keys=True,
                                      separators=(',', ':')))
    out = {
        'ok': True,
        'task': TASK,
        'curves_count': len(per_curve),
        'placements_count': len(placement_names),
        'cooled_C': C,
        'all_prime_r': bool(all_prime),
        'zero_s3_violations': bool(all_s3_zero),
        'zero_kernel_violations': bool(all_kernel_zero),
        'all_rank_le_k_minus_1': bool(all_rank_lt_k),
        'all_dense_rank_matches': bool(all_dense_ok),
        'all_brute_enumeration_matches': bool(all_brute_ok),
        'lowest_only_placement_above_2_5': bool(lowest_only_above),
        'placements_above_2_5_count': len(above),
    }
    for name in placement_names:
        out[f'pooled_Z_R_{name}'] = round(pooled_Z_R[name], 12)
        out[f'pooled_Z_rank_{name}'] = round(pooled_Z_rank[name], 12)
        out[f'max_abs_z_R_{name}'] = round(max_abs_z_R[name], 12)
    for c in per_curve:
        p = c['p']
        out[f'b_{p}'] = c['b']
        out[f'r_{p}'] = c['r']
        out[f'k_{p}'] = c['k']
        for name in placement_names:
            pl = c['placements'][name]
            out[f'R_{name}_{p}'] = pl['R']
            out[f'rank_{name}_{p}'] = pl['rank']
            out[f'z_R_{name}_{p}'] = round(pl['z_R'], 12)
            out[f'z_rank_{name}_{p}'] = round(pl['z_rank'], 12)
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True,
                                             separators=(',', ':')))


if __name__ == '__main__':
    main()

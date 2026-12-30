#!/usr/bin/env python3
"""T-10418: alpha=2.0 interval F_r-rank deficit recurrence on larger curves.

Uses the canonical discrete-log pair-hashing census from T-10414.
"""
import json
import math
import random

TASK = 'T-10418'
PRIMES = [35023, 40009, 45007, 50021, 55009, 60013]
C = 60
SEED_BASE = 20261230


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
    cnt = 1
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            cnt += 1
        elif legendre(rhs, p) == 1:
            cnt += 2
    return cnt


def select_curve(p):
    a = 1
    for b in range(1, p):
        if (4 + 27 * b * b) % p == 0:
            continue
        r = count_points(p, a, b)
        if r != p and is_prime(r):
            return a, b, r
    raise RuntimeError('no curve')


def make_inv_table(p):
    inv = [0] * p
    if p > 1:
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


def valid_points(p, a, b):
    pts = []
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif legendre(rhs, p) == 1:
            y = sqrt_mod_p(rhs, p)
            pts.append((x, y))
            if (p - y) % p != y:
                pts.append((x, (p - y) % p))
    return pts


def semaev_s3(xi, xj, xl, p, a, b):
    xi_xj = xi * xj % p
    term1 = (xi - xj) % p
    term1 = term1 * term1 % p * (xl * xl % p) % p
    mid = ((xi + xj) % p * ((xi_xj + a) % p) + 2 * b) % p
    term2 = 2 * mid % p * xl % p
    term3 = (xi_xj - a) % p
    term3 = term3 * term3 % p
    term4 = 4 * b % p * ((xi + xj) % p) % p
    return (term1 - term2 + term3 - term4) % p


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


def analyze_base(xs, ns, p, a, b, r):
    k = len(xs)
    half = (r - 1) // 2
    pos = [-1] * (half + 1)
    for idx, n in enumerate(ns):
        pos[n] = idx
    rows = []
    s3_bad = 0
    kernel_bad = 0
    for i in range(k):
        ni = ns[i]
        xi = xs[i]
        for j in range(i + 1, k):
            nj = ns[j]
            xj = xs[j]
            # s = +1
            t = ni + nj
            if t >= r:
                t -= r
            if t:
                canon = t if t <= half else r - t
                l = pos[canon]
                if l > j:
                    nl = ns[l]
                    eps = -1 if t == nl else 1
                    rows.append(((i, 1), (j, 1 % r), (l, eps % r)))
                    if semaev_s3(xi, xj, xs[l], p, a, b) != 0:
                        s3_bad += 1
                    if (ni + nj + eps * nl) % r != 0:
                        kernel_bad += 1
            # s = -1
            t = ni - nj
            if t < 0:
                t += r
            if t:
                canon = t if t <= half else r - t
                l = pos[canon]
                if l > j:
                    nl = ns[l]
                    eps = -1 if t == nl else 1
                    rows.append(((i, 1), (j, (-1) % r), (l, eps % r)))
                    if semaev_s3(xi, xj, xs[l], p, a, b) != 0:
                        s3_bad += 1
                    if (ni - nj + eps * nl) % r != 0:
                        kernel_bad += 1
    rk = rank_sparse(rows, k, r)
    return len(rows), rk, s3_bad, kernel_bad


def sample_mean_sd(vals):
    m = sum(vals) / len(vals)
    var = sum((v - m) ** 2 for v in vals) / (len(vals) - 1)
    return m, math.sqrt(var)


def main():
    per_curve = []
    all_prime = True
    all_s3_zero = True
    all_kernel_zero = True
    for p in PRIMES:
        a, b, r = select_curve(p)
        assert is_prime(r) and r != p
        a_mod = a
        # pick first affine point by increasing x as generator G
        G = None
        for x in range(p):
            rhs = (x * x % p * x + a_mod * x + b) % p
            if rhs != 0 and legendre(rhs, p) == 1:
                y = sqrt_mod_p(rhs, p)
                G = (x, y)
                break
        assert G is not None
        inv = make_inv_table(p)
        half = (r - 1) // 2
        xcoord = [None] * (half + 1)
        T = None
        for t in range(1, half + 1):
            T = ec_add(T, G, p, a_mod, inv)
            assert T is not None
            xcoord[t] = T[0]
        assert len(set(xcoord[1:half + 1])) == half
        R_T = ec_add(T, G, p, a_mod, inv)
        # verify r*G = O by continuing only if needed? half*G + (half+1)G check
        # use double-and-add scalar check for certainty
        def ec_mul(k, P):
            R = None
            B = P
            while k:
                if k & 1:
                    R = ec_add(R, B, p, a_mod, inv)
                B = ec_add(B, B, p, a_mod, inv)
                k >>= 1
            return R
        assert ec_mul(r, G) is None

        entries = [(xcoord[t], t) for t in range(1, half + 1)]
        entries.sort(key=lambda z: z[0])
        k = math.isqrt(2 * r)
        int_entries = entries[:k]
        xs_int = [z[0] for z in int_entries]
        ns_int = [z[1] for z in int_entries]
        R_int, rank_int, s3_bad, ker_bad = analyze_base(xs_int, ns_int, p, a_mod, b, r)

        rng = random.Random(SEED_BASE + p)
        ctrl_R = []
        ctrl_rank = []
        ctrl_s3 = 0
        ctrl_ker = 0
        for c in range(C):
            chosen_idx = sorted(rng.sample(range(half), k))
            chosen = [entries[t] for t in chosen_idx]
            chosen.sort(key=lambda z: z[0])
            xs = [z[0] for z in chosen]
            ns = [z[1] for z in chosen]
            Rc, rankc, s3c, kerc = analyze_base(xs, ns, p, a_mod, b, r)
            ctrl_R.append(Rc)
            ctrl_rank.append(rankc)
            ctrl_s3 += s3c
            ctrl_ker += kerc
        mean_R, sd_R = sample_mean_sd(ctrl_R)
        mean_rank, sd_rank = sample_mean_sd(ctrl_rank)
        z_R = (R_int - mean_R) / sd_R if sd_R else 0.0
        z_rank = (rank_int - mean_rank) / sd_rank if sd_rank else 0.0
        all_s3_zero = all_s3_zero and (s3_bad == 0 and ctrl_s3 == 0)
        all_kernel_zero = all_kernel_zero and (ker_bad == 0 and ctrl_ker == 0)
        all_prime = all_prime and is_prime(r) and r != p
        per_curve.append({
            'p': p, 'a': a_mod, 'b': b, 'r': r, 'k': k,
            'R': R_int, 'rank': rank_int,
            'mean_R': mean_R, 'sd_R': sd_R,
            'mean_rank': mean_rank, 'sd_rank': sd_rank,
            'z_R': z_R, 'z_rank': z_rank,
            's3_violations': s3_bad, 'kernel_violations': ker_bad,
            'ctrl_s3_violations': ctrl_s3, 'ctrl_kernel_violations': ctrl_ker,
        })

    pooled_Z_R = sum(z['z_R'] for z in per_curve) / math.sqrt(len(per_curve))
    pooled_Z_rank = sum(z['z_rank'] for z in per_curve) / math.sqrt(len(per_curve))
    neg_count = sum(1 for z in per_curve if z['z_rank'] < -1.0)
    hypothesis_supported = bool(
        all_prime and all_s3_zero and all_kernel_zero
        and pooled_Z_rank < -2.5 and neg_count >= 3
    )
    detail = {
        'task': TASK, 'per_curve': per_curve,
        'pooled_Z_R': pooled_Z_R, 'pooled_Z_rank': pooled_Z_rank,
        'curves_with_neg_z_rank': neg_count,
        'hypothesis_supported': hypothesis_supported,
    }
    print('DETAIL_JSON: ' + json.dumps(detail, sort_keys=True, separators=(',', ':')))
    out = {
        'ok': True,
        'task': TASK,
        'curves_count': len(per_curve),
        'cooled_C': C,
        'pooled_Z_R': round(pooled_Z_R, 12),
        'pooled_Z_rank': round(pooled_Z_rank, 12),
        'curves_with_neg_z_rank': neg_count,
        'all_prime_r': bool(all_prime),
        'zero_s3_violations': bool(all_s3_zero),
        'zero_kernel_violations': bool(all_kernel_zero),
        'hypothesis_supported': hypothesis_supported,
        'criterion_pooled_rank_lt_minus2_5': bool(pooled_Z_rank < -2.5),
        'criterion_neg_count_ge_3': bool(neg_count >= 3),
    }
    for z in per_curve:
        p = z['p']
        out[f'R_{p}'] = z['R']
        out[f'rank_{p}'] = z['rank']
        out[f'z_R_{p}'] = round(z['z_R'], 12)
        out[f'z_rank_{p}'] = round(z['z_rank'], 12)
        out[f'b_{p}'] = z['b']
        out[f'r_{p}'] = z['r']
        out[f'k_{p}'] = z['k']
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()

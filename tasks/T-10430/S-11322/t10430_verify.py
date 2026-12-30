#!/usr/bin/env python3
"""T-10430: exact N/3 Kummer-line degree collapse on six next small primes.

Deterministic pure-Python + numpy exact modular linear algebra verification.
"""
import json
import math
import numpy as np

PRIMES = [193, 197, 199, 211, 223, 227]
TASK = 'T-10430'


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    s = 0
    for x in range(p):
        s += legendre((x * x * x + a * x + b) % p, p)
    return p + 1 + s


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        lam = (3 * x1 * x1 + a) * pow(2 * y1 % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    while k:
        if k & 1:
            R = ec_add(R, P, p, a)
        P = ec_add(P, P, p, a)
        k >>= 1
    return R


def first_point(p, a, b):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        if legendre(rhs, p) == 1:
            for y in range(1, p):
                if y * y % p == rhs:
                    return (x, y)
    raise RuntimeError('no affine point')


def rank_mod(M, p):
    A = np.array(M, dtype=np.int64, copy=True) % p
    nr, nc = A.shape
    if nr == 0 or nc == 0:
        return 0
    rank = 0
    for col in range(nc):
        if rank >= nr:
            break
        nz = np.nonzero(A[rank:, col])[0]
        if nz.size == 0:
            continue
        piv = rank + int(nz[0])
        if piv != rank:
            A[[rank, piv]] = A[[piv, rank]]
        inv = pow(int(A[rank, col]), p - 2, p)
        if inv != 1:
            A[rank] = (A[rank] * inv) % p
        if rank + 1 < nr:
            fac = A[rank + 1:, col].copy()
            idx = np.nonzero(fac)[0]
            if idx.size:
                A[rank + 1 + idx] = (A[rank + 1 + idx] - fac[idx, None] * A[rank][None, :]) % p
        rank += 1
    return rank


def make_matrix(xs, ys, d, p):
    N = len(xs)
    C = 2 * (d + 1)
    M = np.empty((N, C), dtype=np.int64)
    for i in range(N):
        x = xs[i]
        y = ys[i]
        pw = 1
        for e in range(d + 1):
            M[i, e] = pw
            M[i, d + 1 + e] = (-y * pw) % p
            pw = (pw * x) % p
    return M


def full_col_rank(xs, ys, d, p):
    C = 2 * (d + 1)
    if C > len(xs):
        return False
    return rank_mod(make_matrix(xs, ys, d, p), p) == C


def exact_degree(xs, ys, p):
    N = len(xs)
    D = N // 2
    if full_col_rank(xs, ys, D - 1, p):
        return D
    lo, hi = 0, D - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if full_col_rank(xs, ys, mid, p):
            lo = mid + 1
        else:
            hi = mid
    return lo


def main():
    curves = []
    for p in PRIMES:
        bound = math.sqrt(2 * p)
        found = []
        for a in range(1, p):
            if len(found) == 2:
                break
            for b in range(1, p):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                r = count_points(p, a, b)
                if is_prime(r) and abs(p + 1 - r) < bound:
                    found.append((p, a, b, r, (r - 1) // 2))
                    if len(found) == 2:
                        break
        assert len(found) == 2
        curves.extend(found)
    assert len(curves) == 12

    curve_rows = []
    result_rows = []
    r1_ok = True
    r5_ok = True
    r1_count = 0
    r5_count = 0
    for p, a, b, r, N in curves:
        assert is_prime(r)
        assert (4 * a * a * a + 27 * b * b) % p != 0
        assert abs(p + 1 - r) < math.sqrt(2 * p)
        P = first_point(p, a, b)
        assert ec_mul(r, P, p, a) is None
        xs = []
        Q = None
        for k in range(1, N + 1):
            Q = ec_add(Q, P, p, a)
            assert Q is not None
            xs.append(Q[0])
        assert len(set(xs)) == N
        for k in (1, N):
            assert ec_mul(k, P, p, a)[0] == xs[k - 1]
        curve_rows.append({'p': p, 'a': a, 'b': b, 'r': r, 'N': N, 'r_mod6': r % 6})

        if r % 6 == 1:
            r1_count += 1
            n0 = 2 * N // 3
            ns = [n0, n0 + 1]
            ok_here = True
            recs = []
            for idx, n in enumerate(ns):
                ys = []
                for k in range(1, N + 1):
                    t = (n * k) % r
                    m = t if t <= N else r - t
                    ys.append(xs[m - 1])
                d = exact_degree(xs, ys, p)
                gap = N // 2 - d
                target = N // 3 + idx
                recs.append({'p': p, 'a': a, 'b': b, 'r': r, 'N': N,
                             'n': n, 'exact_degree': d, 'gap': gap,
                             'claimed_target': target})
                ok_here = ok_here and (d == target)
            if not ok_here:
                r1_ok = False
            result_rows.extend(recs)
        elif r % 6 == 5:
            r5_count += 1
            n0 = (2 * N) // 3
            ns = [n0, n0 + 1]
            recs = []
            for n in ns:
                ys = []
                for k in range(1, N + 1):
                    t = (n * k) % r
                    m = t if t <= N else r - t
                    ys.append(xs[m - 1])
                d = exact_degree(xs, ys, p)
                gap = N // 2 - d
                recs.append({'p': p, 'a': a, 'b': b, 'r': r, 'N': N,
                             'n': n, 'exact_degree': d, 'gap': gap,
                             'claimed_target': None})
                if gap > 1:
                    r5_ok = False
            result_rows.extend(recs)
        else:
            raise AssertionError((p, r, r % 6))

    hypothesis_supported = bool(r1_ok and r5_ok)
    r1_gaps = [z['gap'] for z in result_rows if z['claimed_target'] is not None]
    exception_rows = [z for z in result_rows if z['claimed_target'] is not None
                      and z['exact_degree'] != z['claimed_target']]
    ex = exception_rows[0] if exception_rows else {}
    detail = {
        'task': TASK,
        'curves': curve_rows,
        'results': result_rows,
        'hypothesis_supported': hypothesis_supported,
    }
    print('DETAIL_JSON: ' + json.dumps(detail, sort_keys=True, separators=(',', ':')))
    out = {
        'ok': True,
        'task': TASK,
        'curves_count': len(curve_rows),
        'results_count': len(result_rows),
        'r1_count': r1_count,
        'r5_count': r5_count,
        'all_r1_formula_holds': bool(r1_ok),
        'all_r5_gap_le_1': bool(r5_ok),
        'hypothesis_supported': hypothesis_supported,
        'r1_result_count': len(r1_gaps),
        'max_r1_gap': max(r1_gaps) if r1_gaps else 0,
        'min_r1_gap': min(r1_gaps) if r1_gaps else 0,
        'exception_count': len(exception_rows),
        'exception_p': int(ex.get('p', 0)),
        'exception_a': int(ex.get('a', 0)),
        'exception_b': int(ex.get('b', 0)),
        'exception_r': int(ex.get('r', 0)),
        'exception_N': int(ex.get('N', 0)),
        'exception_n': int(ex.get('n', 0)),
        'exception_exact_degree': int(ex.get('exact_degree', 0)),
        'exception_claimed_target': int(ex.get('claimed_target', 0)),
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()

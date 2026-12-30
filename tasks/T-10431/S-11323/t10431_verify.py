#!/usr/bin/env python3
"""T-10431: scaling test of N/3 Kummer-line degree collapse on larger curves."""
import json
import math
import numpy as np

TASK = 'T-10431'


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


def null_vector(xs, ys, d, p):
    M = make_matrix(xs, ys, d, p)
    A = np.array(M, dtype=np.int64, copy=True) % p
    nr, nc = A.shape
    pivcols = []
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
        fac = A[:, col].copy()
        idx = np.nonzero(fac)[0]
        idx = idx[idx != rank]
        if idx.size:
            A[idx] = (A[idx] - fac[idx, None] * A[rank][None, :]) % p
        pivcols.append(col)
        rank += 1
    pivset = set(pivcols)
    free = [c for c in range(nc) if c not in pivset]
    if not free:
        return None
    v = [0] * nc
    f = free[0]
    v[f] = 1
    for ri, pc in enumerate(pivcols):
        v[pc] = int((-A[ri, f]) % p)
    return v


def verify_null(xs, ys, d, p, v):
    assert len(v) == 2 * (d + 1)
    for x, y in zip(xs, ys):
        av = 0
        bv = 0
        for j in range(d, -1, -1):
            av = (av * x + v[j]) % p
            bv = (bv * x + v[d + 1 + j]) % p
        if (av - y * bv) % p != 0:
            return False
    return True


def next_prime(n):
    while not is_prime(n):
        n += 1
    return n


def select_curves():
    curves = []
    p = 1009
    while len(curves) < 3:
        p = next_prime(p)
        a = 1
        bstar = None
        rstar = None
        bound = 2 * math.sqrt(p)
        for b in range(1, p):
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            r = count_points(p, a, b)
            if r != p and is_prime(r) and r % 6 == 1 and abs(p + 1 - r) < bound:
                bstar = b
                rstar = r
                break
        if bstar is not None:
            curves.append((p, a, bstar, rstar, (rstar - 1) // 2))
        p += 1
    return curves


def main():
    curves = select_curves()
    curve_rows = []
    result_rows = []
    all_ok = True
    null_verified = 0
    for p, a, b, r, N in curves:
        assert is_prime(p) and is_prime(r)
        assert (4 * a * a * a + 27 * b * b) % p != 0
        assert r % 6 == 1 and N % 3 == 0
        assert abs(p + 1 - r) < 2 * math.sqrt(p)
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
        curve_rows.append({'p': p, 'a': a, 'b': b, 'r': r, 'N': N})
        for idx, n in enumerate((2 * N // 3, 2 * N // 3 + 1)):
            ys = []
            for k in range(1, N + 1):
                t = (n * k) % r
                m = t if t <= N else r - t
                ys.append(xs[m - 1])
            d = exact_degree(xs, ys, p)
            gap = N // 2 - d
            target = N // 3 + idx
            nv = null_vector(xs, ys, d, p)
            nv_ok = nv is not None and verify_null(xs, ys, d, p, nv)
            if nv_ok:
                null_verified += 1
            ok_here = (d == target) and nv_ok
            if not ok_here:
                all_ok = False
            result_rows.append({
                'p': p, 'a': a, 'b': b, 'r': r, 'N': N,
                'n': n, 'exact_degree': d, 'gap': gap,
                'target_degree': target, 'matches_hypothesis': bool(d == target),
                'null_nullity_ok': bool(nv_ok),
                'null_vector': nv,
            })
    detail = {'task': TASK, 'curves': curve_rows, 'results': result_rows,
              'hypothesis_supported': bool(all_ok)}
    print('DETAIL_JSON: ' + json.dumps(detail, sort_keys=True, separators=(',', ':')))
    out = {
        'ok': True,
        'task': TASK,
        'curves_count': len(curve_rows),
        'results_count': len(result_rows),
        'all_formula_hold': bool(all_ok),
        'hypothesis_supported': bool(all_ok),
        'null_vectors_verified': null_verified,
        'min_N': min(c['N'] for c in curve_rows),
        'max_N': max(c['N'] for c in curve_rows),
        'max_gap': max(z['gap'] for z in result_rows),
        'min_gap': min(z['gap'] for z in result_rows),
    }
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""T-10347: Kummer-line exact degree gaps on 12 deterministic small prime-order curves.

Pure verification pipeline:
  * Enumerate the first two nonsingular curves y^2=x^3+a*x+b (a then b increasing)
    for each p in {163,167,173,179,181,191} with #E(F_p)=r prime and
    |p+1-r| < sqrt(2p).
  * For each curve, pick the first affine point P by increasing x, verify order r,
    build x_i = x(iP) for i=1..N with N=(r-1)/2.
  * For every non-small n with n^2 > floor((N-1)/2), compute the exact least d
    for which the N x 2(d+1) matrix
        [x_i^0..x_i^d, -sigma_n(x_i) x_i^0..-sigma_n(x_i) x_i^d]
    has a nonzero null vector over F_p. All ranks are computed by exact modular
    Gaussian elimination with numpy int64; selected ranks are cross-checked with
    an independent pure-Python elimination implementation.
  * Extract and directly verify null-vector certificates for every scalar with
    d <= floor(N/2)-14.
"""
import csv
import json
import math
import time
import numpy as np

PRIMES = [163, 167, 173, 179, 181, 191]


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


def count_points_legendre(p, a, b):
    return p + 1 + sum(legendre(x * x * x + a * x + b, p) for x in range(p))


def count_points_bruteforce(p, a, b):
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        for y in range(p):
            if (y * y - rhs) % p == 0:
                cnt += 1
    return cnt


def first_point(p, a, b):
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs == 0:
            continue
        if legendre(rhs, p) == 1:
            for y in range(p):
                if (y * y - rhs) % p == 0:
                    return (x, y)
    raise RuntimeError("no affine point")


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
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add(R, Q, p, a)
        Q = ec_add(Q, Q, p, a)
        k >>= 1
    return R


def x_table(p, a, b, r, N):
    P = first_point(p, a, b)
    xs = []
    Q = None
    for k in range(1, N + 1):
        Q = ec_add(Q, P, p, a)
        assert Q is not None
        xs.append(Q[0])
    assert len(set(xs)) == N
    assert ec_mul(r, P, p, a) is None
    assert all(P != None for _ in [0])
    return xs, P


def rank_numpy(A, p):
    A = np.array(A, dtype=np.int64, copy=True)
    A %= p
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
        r = rank + int(nz[0])
        if r != rank:
            A[[rank, r]] = A[[r, rank]]
        inv = pow(int(A[rank, col]), p - 2, p)
        if inv != 1:
            A[rank] = (A[rank] * inv) % p
        rows = A[rank + 1:, col]
        idx = np.nonzero(rows)[0]
        if idx.size:
            fac = rows[idx].copy()
            A[rank + 1 + idx] = (A[rank + 1 + idx] - fac[:, None] * A[rank][None, :]) % p
        rank += 1
    return rank


def rank_pure(mat, p):
    A = [[int(v) % p for v in row] for row in mat]
    nr = len(A)
    nc = len(A[0]) if nr else 0
    rank = 0
    for col in range(nc):
        if rank >= nr:
            break
        piv = None
        for r in range(rank, nr):
            if A[r][col]:
                piv = r
                break
        if piv is None:
            continue
        if piv != rank:
            A[rank], A[piv] = A[piv], A[rank]
        inv = pow(A[rank][col], p - 2, p)
        rowr = [(v * inv) % p for v in A[rank]]
        A[rank] = rowr
        for r in range(rank + 1, nr):
            f = A[r][col]
            if f:
                A[r] = [(A[r][c] - f * rowr[c]) % p for c in range(nc)]
        rank += 1
    return rank


def build_X(xs, dmax, p):
    N = len(xs)
    X = np.empty((N, dmax + 1), dtype=np.int64)
    for i, x in enumerate(xs):
        v = 1
        for e in range(dmax + 1):
            X[i, e] = v
            v = (v * x) % p
    return X


def matrix_numpy(X, y, d, p):
    yv = np.array(y, dtype=np.int64)
    return np.concatenate([X[:, :d + 1], (-yv[:, None] * X[:, :d + 1]) % p], axis=1)


def matrix_pure(xs, y, d, p):
    rows = []
    for x, yi in zip(xs, y):
        pw = []
        v = 1
        for _ in range(d + 1):
            pw.append(v)
            v = (v * x) % p
        rows.append([val % p for val in pw] + [(-yi * val) % p for val in pw])
    return rows


def full_col_rank_numpy(X, y, d, p, N):
    m = 2 * (d + 1)
    if m > N:
        return False
    M = matrix_numpy(X, y, d, p)
    return rank_numpy(M, p) == m


def exact_degree_numpy(X, y, p, N):
    D = N // 2
    if full_col_rank_numpy(X, y, D - 1, p, N):
        return D
    lo, hi = 0, D - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if full_col_rank_numpy(X, y, mid, p, N):
            lo = mid + 1
        else:
            hi = mid
    return lo


def null_vector_numpy(X, y, d, p):
    M = matrix_numpy(X, y, d, p)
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
        r = rank + int(nz[0])
        if r != rank:
            A[[rank, r]] = A[[r, rank]]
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


def enumerate_curves():
    out = []
    for p in PRIMES:
        bound = math.sqrt(2 * p)
        found = []
        for a in range(1, p):
            if len(found) == 2:
                break
            for b in range(1, p):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                r = count_points_legendre(p, a, b)
                if is_prime(r) and abs(p + 1 - r) < bound:
                    found.append((p, a, b, r, (r - 1) // 2))
                    if len(found) == 2:
                        break
        assert len(found) == 2
        out.extend(found)
    return out


def main():
    t0 = time.time()
    curves = enumerate_curves()
    assert len(curves) == 12
    assert set(c[0] for c in curves) == set(PRIMES)

    rows = []
    summary = []
    hits = []
    pure_checks = 0

    for (p, a, b, r, N) in curves:
        # independent curve/order checks
        assert (4 * a * a * a + 27 * b * b) % p != 0
        assert is_prime(r)
        assert abs(p + 1 - r) < math.sqrt(2 * p)
        assert count_points_bruteforce(p, a, b) == r

        xs, P = x_table(p, a, b, r, N)
        # verify a few direct scalar-multiplication x-coordinates
        for k in (1, 7, N):
            assert ec_mul(k, P, p, a)[0] == xs[k - 1]
        X = build_X(xs, N // 2, p)

        threshold = (N - 1) // 2
        small_n = [n for n in range(1, N + 1) if n * n <= threshold]
        non_small = [n for n in range(1, N + 1) if n * n > threshold]

        # independent pure-Python rank check on first and last non-small scalar
        for n_check in (non_small[0], non_small[-1]):
            y = []
            for k in range(1, N + 1):
                t = (n_check * k) % r
                m = t if t <= N else r - t
                y.append(xs[m - 1])
            d_np = exact_degree_numpy(X, y, p, N)
            # verify with pure Python: full rank at d_np-1, deficient at d_np
            if d_np > 0:
                Mprev = matrix_pure(xs, y, d_np - 1, p)
                assert rank_pure(Mprev, p) == 2 * d_np
            if 2 * (d_np + 1) <= N:
                Mcur = matrix_pure(xs, y, d_np, p)
                assert rank_pure(Mcur, p) < 2 * (d_np + 1)
            pure_checks += 1

        res = []
        for n in non_small:
            y = []
            for k in range(1, N + 1):
                t = (n * k) % r
                m = t if t <= N else r - t
                y.append(xs[m - 1])
            d = exact_degree_numpy(X, y, p, N)
            gap = N // 2 - d
            rows.append([p, a, b, r, N, n, d, gap])
            res.append((n, d, gap))
            if d <= N // 2 - 14:
                nv = null_vector_numpy(X, y, d, p)
                assert nv is not None and len(nv) == 2 * (d + 1)
                assert any(v % p != 0 for v in nv)
                Acoef = nv[:d + 1]
                Bcoef = nv[d + 1:]
                # objective null-vector certificate check at every node
                for xi, yi in zip(xs, y):
                    av = 0
                    bv = 0
                    for j in range(d, -1, -1):
                        av = (av * xi + Acoef[j]) % p
                        bv = (bv * xi + Bcoef[j]) % p
                    assert (av - yi * bv) % p == 0
                # pure-Python rank certification of exact minimality at d
                if d > 0:
                    Mprev = matrix_pure(xs, y, d - 1, p)
                    assert rank_pure(Mprev, p) == 2 * d
                if 2 * (d + 1) <= N:
                    Mcur = matrix_pure(xs, y, d, p)
                    assert rank_pure(Mcur, p) < 2 * (d + 1)
                pure_checks += 1
                hits.append({
                    'p': p, 'a': a, 'b': b, 'r': r, 'N': N, 'n': n,
                    'exact_degree': d, 'floor_half_N': N // 2, 'gap': gap,
                    'null_vector': nv,
                })

        best = max(res, key=lambda z: z[2])
        summary.append({
            'p': p, 'a': a, 'b': b, 'r': r, 'N': N,
            'non_small_count': len(non_small), 'small_n': small_n,
            'min_exact_degree': min(z[1] for z in res),
            'max_gap': best[2], 'best_n': best[0],
        })

    # write artifacts
    with open('exact_degrees.csv', 'w', newline='') as f:
        w = csv.writer(f)
        w.writerow(['p', 'a', 'b', 'r', 'N', 'n', 'exact_degree', 'gap'])
        w.writerows(rows)

    result = {
        'ok': True,
        'task': 'T-10347',
        'curves_count': len(curves),
        'curves': [{'p': p, 'a': a, 'b': b, 'r': r, 'N': N} for p, a, b, r, N in curves],
        'total_non_small_scalars': len(rows),
        'threshold_gap': 14,
        'hits_count': len(hits),
        'hits': [{'p': h['p'], 'a': h['a'], 'b': h['b'], 'r': h['r'], 'N': h['N'],
                  'n': h['n'], 'exact_degree': h['exact_degree'], 'gap': h['gap']}
                 for h in hits],
        'hypothesis_supported': len(hits) > 0,
        'max_gap': max(h['gap'] for h in hits) if hits else max(s['max_gap'] for s in summary),
        'pure_python_cross_checks': pure_checks,
        'summary': summary,
    }
    with open('results_summary.json', 'w') as f:
        json.dump(result, f, indent=1, sort_keys=True)
    with open('null_certificates.json', 'w') as f:
        json.dump(hits, f, indent=1)

    # human-readable line to stderr; final stdout line remains pure JSON
    import sys
    print('T-10347 completed in %.2fs: %d curves, %d non-small scalars, %d hits (gap>=14), max_gap=%d' % (
        time.time() - t0, len(curves), len(rows), len(hits), result['max_gap']), file=sys.stderr)
    print(json.dumps(result, sort_keys=True, separators=(',', ':')))


if __name__ == '__main__':
    main()

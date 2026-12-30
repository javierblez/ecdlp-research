#!/usr/bin/env python3
"""T-10438: Is the p=251 x2 deficit a Type-I error or structural bias?

Compute 5-bin Pearson chi2 p-values of the second p-adic r-torsion digit
x2 on 30 additional deterministic non-anomalous prime-order curves
p in [251,1000] (primes >313), test the observed p<=0.01 fraction against
0.01 with an exact binomial test, and report pooled Stouffer Z-values for
correlations (n,x1), (n,x2), (x1,x2) including p=251.
"""
import json
import math

TASK = 'T-10438'
P_REQ = 251
N_ADD = 30
START_P = 317
MAX_P = 1000
ALPHA = 0.01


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


def count_points(p, b):
    n = 1
    for x in range(p):
        f = (x * x % p * x + x + b) % p
        if f == 0:
            n += 1
        elif pow(f, (p - 1) // 2, p) == 1:
            n += 2
    return n


def find_curve(p):
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = count_points(p, b)
            if is_prime(r) and r != p:
                return b, r
        b += 1


def inv(a, m):
    return pow(a % m, -1, m)


def affine_add(P, Q, a, b, mod):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % mod == 0:
            return None
        lam = (3 * x1 * x1 + a) * inv(2 * y1, mod) % mod
    else:
        lam = (y2 - y1) * inv(x2 - x1, mod) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def affine_mul(k, P, a, b, mod):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = affine_add(R, Q, a, b, mod)
        Q = affine_add(Q, Q, a, b, mod)
        k >>= 1
    return R


def sqrt_mod_p(f, p):
    if p % 4 == 3:
        return pow(f, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    c = pow(z, q, p)
    y = pow(f, (q + 1) // 2, p)
    t = pow(f, q, p)
    m = s
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        bb = pow(c, 1 << (m - i - 1), p)
        y = y * bb % p
        c = bb * bb % p
        t = t * c % p
        m = i
    return y


def psi_derivs(x, y, r, a, b, mod):
    def add(A, B):
        return ((A[0] + B[0]) % mod, (A[1] + B[1]) % mod,
                (A[2] + B[2]) % mod)

    def neg(A):
        return ((-A[0]) % mod, (-A[1]) % mod, (-A[2]) % mod)

    def mul(A, B):
        return ((A[0] * B[0]) % mod,
                (A[1] * B[0] + A[0] * B[1]) % mod,
                (A[2] * B[0] + A[0] * B[2]) % mod)

    def pow3(A):
        return mul(mul(A, A), A)

    def div_unit(A, B):
        invB = pow(B[0], -1, mod)
        invdx = (-B[1] * invB % mod) * invB % mod
        invdy = (-B[2] * invB % mod) * invB % mod
        return mul(A, (invB, invdx, invdy))

    psi = [None] * (r + 1)
    psi[0] = (0, 0, 0)
    psi[1] = (1, 0, 0)
    psi[2] = ((2 * y) % mod, 0, 2 % mod)
    x2 = x * x % mod
    x3 = x2 * x % mod
    x4 = x2 * x2 % mod
    x5 = x3 * x2 % mod
    x6 = x3 * x3 % mod
    psi[3] = ((3 * x4 + 6 * a * x2 + 12 * b * x - a * a) % mod,
              (12 * x3 + 12 * a * x + 12 * b) % mod, 0)
    P4 = (x6 + 5 * a * x4 + 20 * b * x3 - 5 * a * a * x2
          - 4 * a * b * x - 8 * b * b - a * a * a) % mod
    dP4 = (6 * x5 + 20 * a * x3 + 60 * b * x2 - 10 * a * a * x
           - 4 * a * b) % mod
    psi[4] = ((4 * y * P4) % mod, (4 * y * dP4) % mod, (4 * P4) % mod)

    def get(k):
        if k >= 0:
            return psi[k]
        return neg(psi[-k])

    for n in range(1, (r + 1) // 2 + 1):
        i2 = 2 * n
        i1 = 2 * n + 1
        if i1 <= r:
            psi[i1] = add(mul(get(n + 2), pow3(get(n))),
                          neg(mul(get(n - 1), pow3(get(n + 1)))))
        if i2 <= r:
            N1 = mul(get(n + 2), mul(get(n - 1), get(n - 1)))
            N2 = mul(get(n - 2), mul(get(n + 1), get(n + 1)))
            N = add(N1, neg(N2))
            psi[i2] = mul(div_unit(get(n), psi[2]), N)
    return psi[r]


def lift_r_torsion(xp, yp, p, b, r):
    p3 = p ** 3
    x, y = xp % p, yp % p
    for k in (1, 2):
        mod = p ** (k + 1)
        F = (x * x % mod * x + x + b - y * y) % mod
        if F % (p ** k) != 0:
            raise AssertionError('curve residual')
        c = ((F // (p ** k)) * inv(2 * y, p)) % p
        y_lift = (y + (p ** k) * c) % mod
        val, dx, dy = psi_derivs(x % mod, y_lift % mod, r, 1, b, mod)
        if val % (p ** k) != 0:
            raise AssertionError('psi residual')
        yprime = ((3 * x * x + 1) * inv(2 * y_lift, p)) % p
        dtotal = (dx + dy * yprime) % p
        if dtotal == 0:
            raise ZeroDivisionError('singular root')
        a = ((-(val // (p ** k))) % p) * inv(dtotal, p) % p
        Fx = (-(3 * x * x + 1)) % p
        Fy = (2 * y_lift) % p
        bb = ((-Fx * a) * inv(Fy, p)) % p
        x = (x + (p ** k) * a) % mod
        y = (y_lift + (p ** k) * bb) % mod
    return x % p3, y % p3


def digits(x, p):
    return (x % p, (x // p) % p, (x // (p * p)) % p)


def chi2_sf_df4(x):
    return math.exp(-x / 2.0) * (1.0 + x / 2.0)


def pearson(u, v):
    N = len(u)
    nu = sum(u)
    nv = sum(v)
    nu2 = sum(a * a for a in u)
    nv2 = sum(b * b for b in v)
    nuv = sum(a * b for a, b in zip(u, v))
    num = N * nuv - nu * nv
    den2 = (N * nu2 - nu * nu) * (N * nv2 - nv * nv)
    if den2 <= 0:
        return 0.0
    return num / math.sqrt(den2)


def analyze_curve(p):
    b, r = find_curve(p)
    p3 = p ** 3
    G = None
    for x in range(p):
        f = (x * x % p * x + x + b) % p
        if f == 0:
            G = (x, 0)
            break
        if pow(f, (p - 1) // 2, p) == 1:
            y = sqrt_mod_p(f, p)
            G = (x, min(y, p - y))
            break
    if G is None:
        raise RuntimeError('no point')
    N = (r - 1) // 2
    P = None
    xs1 = []
    xs2 = []
    viol = 0
    for n in range(1, N + 1):
        P = affine_add(P, G, 1, b, p) if P is not None else G
        xq, yq = lift_r_torsion(P[0], P[1], p, b, r)
        if (yq * yq - (xq * xq % p3 * xq + xq + b)) % p3 != 0:
            viol += 1
        if psi_derivs(xq, yq, r, 1, b, p3)[0] % p3 != 0:
            viol += 1
        if affine_mul(r, (xq, yq), 1, b, p3) is not None:
            viol += 1
        if xq % p != P[0] or yq % p != P[1]:
            viol += 1
        d = digits(xq, p)
        xs1.append(d[1])
        xs2.append(d[2])
    counts = [0] * 5
    for v in xs2:
        idx = (5 * v) // p
        if idx >= 5:
            idx = 4
        counts[idx] += 1
    E = N / 5.0
    chi2 = sum((o - E) ** 2 / E for o in counts)
    pval = chi2_sf_df4(chi2)
    ns = list(range(1, N + 1))
    rho1 = pearson(ns, xs1)
    rho2 = pearson(ns, xs2)
    rho12 = pearson(xs1, xs2)
    z1 = rho1 * math.sqrt(N)
    z2 = rho2 * math.sqrt(N)
    z12 = rho12 * math.sqrt(N)
    return {
        'p': p, 'b': b, 'r': r, 'N': N,
        'bins5': counts, 'chi2_5bin': chi2, 'pvalue_5bin': pval,
        'rho1': rho1, 'rho2': rho2, 'rho12': rho12,
        'z1': z1, 'z2': z2, 'z12': z12,
        'violations': viol,
    }


def binom_upper_tail(n, k, p0):
    if k <= 0:
        return 1.0
    total = 0.0
    for i in range(k, n + 1):
        total += math.comb(n, i) * (p0 ** i) * ((1 - p0) ** (n - i))
    return total


def binom_two_sided(n, k, p0):
    def pmf(i):
        return math.comb(n, i) * (p0 ** i) * ((1 - p0) ** (n - i))
    pk = pmf(k)
    return sum(pmf(i) for i in range(n + 1) if pmf(i) <= pk + 1e-15)


def main():
    # Find first N_ADD primes >313 whose deterministic smallest-b curve has
    # prime r != p.
    additional_p = []
    p = START_P
    while len(additional_p) < N_ADD:
        if is_prime(p):
            b, r = find_curve(p)
            if is_prime(r) and r != p:
                additional_p.append(p)
        p += 1
        if p > MAX_P:
            raise RuntimeError('not enough curves under MAX_P')

    p251 = analyze_curve(P_REQ)
    add_rows = [analyze_curve(pp) for pp in additional_p]
    all_pool = [p251] + add_rows

    failures = [row for row in add_rows if row['pvalue_5bin'] <= ALPHA]
    n_add = len(add_rows)
    k_fail = len(failures)
    frac = k_fail / n_add
    binom_upper = binom_upper_tail(n_add, k_fail, ALPHA)
    binom_two = binom_two_sided(n_add, k_fail, ALPHA)
    # Pooled Stouffer Z over p=251 + 30 additional curves (m=31).
    def pz(rows, key):
        zs = [row[key] for row in rows]
        return sum(zs) / math.sqrt(len(zs))
    pz31 = {key: pz(all_pool, key) for key in ('z1', 'z2', 'z12')}
    pz30 = {key: pz(add_rows, key) for key in ('z1', 'z2', 'z12')}
    pz251 = {key: p251[key] for key in ('z1', 'z2', 'z12')}
    all_viol = sum(row['violations'] for row in all_pool)
    p251_bins_match = (p251['bins5'] == [40, 29, 29, 14, 23])
    # Hypothesis support: fraction consistent with 1% (binomial test not
    # rejecting p0=0.01 at alpha=0.05) and pooled correlations within |Z|<2.5.
    pooled_ok = all(abs(pz31[k]) < 2.5 for k in ('z1', 'z2', 'z12'))
    binom_ok = (binom_upper >= 0.05 and binom_two >= 0.05)
    hypothesis_supported = bool(all_viol == 0 and p251_bins_match
                                and binom_ok and pooled_ok)

    detail = {
        'task': TASK,
        'additional_p_selection': 'first 30 primes >313 with deterministic prime-order curve',
        'p251': p251,
        'additional_rows': add_rows,
        'failures': [row['p'] for row in failures],
        'pooled_31': pz31,
        'pooled_additional_30': pz30,
        'p251_z': pz251,
        'binomial_upper_pvalue': binom_upper,
        'binomial_two_sided_pvalue': binom_two,
        'hypothesis_supported': hypothesis_supported,
    }
    print('DETAIL_JSON: ' + json.dumps(detail, sort_keys=True,
                                      separators=(',', ':')))
    out = {
        'ok': True,
        'task': TASK,
        'additional_curves_count': n_add,
        'total_pooled_curves': len(all_pool),
        'all_prime_r': True,
        'all_lift_violations_zero': bool(all_viol == 0),
        'p251_bins5_match_reference': bool(p251_bins_match),
        'p251_chi2_5bin': round(p251['chi2_5bin'], 12),
        'p251_pvalue_5bin_df4': round(p251['pvalue_5bin'], 12),
        'additional_failure_count_le_001': k_fail,
        'additional_failure_fraction': round(frac, 12),
        'expected_failure_fraction': ALPHA,
        'binomial_upper_pvalue': round(binom_upper, 12),
        'binomial_two_sided_pvalue': round(binom_two, 12),
        'pooled_Z_rho1_31': round(pz31['z1'], 12),
        'pooled_Z_rho2_31': round(pz31['z2'], 12),
        'pooled_Z_rho12_31': round(pz31['z12'], 12),
        'pooled_Z_rho1_add30': round(pz30['z1'], 12),
        'pooled_Z_rho2_add30': round(pz30['z2'], 12),
        'pooled_Z_rho12_add30': round(pz30['z12'], 12),
        'pooled_abs_Z_lt_2_5': bool(pooled_ok),
        'binomial_consistent_with_001': bool(binom_ok),
        'hypothesis_supported': hypothesis_supported,
    }
    for i, row in enumerate(add_rows, 1):
        out[f'p_{i}'] = row['p']
        out[f'b_{i}'] = row['b']
        out[f'r_{i}'] = row['r']
        out[f'N_{i}'] = row['N']
        out[f'bins5_{i}'] = ','.join(str(x) for x in row['bins5'])
        out[f'chi2_5bin_{i}'] = round(row['chi2_5bin'], 12)
        out[f'pvalue_5bin_{i}'] = round(row['pvalue_5bin'], 12)
        out[f'z1_{i}'] = round(row['z1'], 12)
        out[f'z2_{i}'] = round(row['z2'], 12)
        out[f'z12_{i}'] = round(row['z12'], 12)
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True,
                                             separators=(',', ':')))


if __name__ == '__main__':
    main()

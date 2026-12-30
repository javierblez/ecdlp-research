#!/usr/bin/env python3
"""T-10437: Chi2 binning and df sensitivity of the p=251 x2 deficit.

Recomputes second p-adic digits x2 of the unique r-torsion lifts on the
12 T-10354 deterministic non-anomalous prime-order curves
E/F_p: y^2=x^3+x+b (p in {251,...,313}, smallest b with prime r!=p),
then reports 5-bin and 10-bin equal-width Pearson chi2 tests (df=k-1),
exact multinomial tail probabilities and 10000-sample Monte Carlo null
distributions for the p=251 counts.
"""
import json
import math
import random

TASK = 'T-10437'
PRIMES = [251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313]
MC_SAMPLES = 10000
MC_SEED_BASE = 20261230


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


def psi_derivs(x, y, r, a, b, mod):
    """Return (psi_r, d psi_r/dx, d psi_r/dy) mod mod at (x,y)."""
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
    """Hensel/Newton lift of (xp,yp) to psi_r=0 on E over Z/p^3Z."""
    p3 = p ** 3
    x, y = xp % p, yp % p
    for k in (1, 2):
        mod = p ** (k + 1)
        # Lift y along the curve at fixed x mod p^k.
        F = (x * x % mod * x + x + b - y * y) % mod
        if F % (p ** k) != 0:
            raise AssertionError('curve residual not divisible by p^k')
        c = ((F // (p ** k)) * inv(2 * y, p)) % p
        y_lift = (y + (p ** k) * c) % mod
        # Newton step on psi_r using total x-derivative on the curve.
        val, dx, dy = psi_derivs(x % mod, y_lift % mod, r, 1, b, mod)
        if val % (p ** k) != 0:
            raise AssertionError('psi_r residual not divisible by p^k')
        yprime = ((3 * x * x + 1) * inv(2 * y_lift, p)) % p
        dtotal = (dx + dy * yprime) % p
        if dtotal == 0:
            raise ZeroDivisionError('singular r-torsion root mod p')
        a = ((-(val // (p ** k))) % p) * inv(dtotal, p) % p
        # Curve correction for y at the new x.
        Fx = (-(3 * x * x + 1)) % p
        Fy = (2 * y_lift) % p
        bb = ((-Fx * a) * inv(Fy, p)) % p
        x = (x + (p ** k) * a) % mod
        y = (y_lift + (p ** k) * bb) % mod
    return x % p3, y % p3


def digits(x, p):
    return (x % p, (x // p) % p, (x // (p * p)) % p)


def gammainc_q(a, x):
    """Regularized upper incomplete gamma Q(a,x)."""
    if x <= 0.0:
        return 1.0
    gln = math.lgamma(a)
    if x < a + 1.0:
        ap = a
        summ = 1.0 / a
        delt = summ
        for _ in range(1000):
            ap += 1.0
            delt *= x / ap
            summ += delt
            if abs(delt) < abs(summ) * 1e-15:
                break
        P = summ * math.exp(-x + a * math.log(x) - gln)
        return 1.0 - P
    b = x + 1.0 - a
    c = 1.0 / 1e-300
    d = 1.0 / b
    h = d
    for i in range(1, 1000):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        if abs(d) < 1e-300:
            d = 1e-300
        c = b + an / c
        if abs(c) < 1e-300:
            c = 1e-300
        d = 1.0 / d
        delt = d * c
        h *= delt
        if abs(delt - 1.0) < 1e-15:
            break
    return math.exp(-x + a * math.log(x) - gln) * h


def chi2_sf(x, df):
    return gammainc_q(df / 2.0, x / 2.0)


def bin_counts(xs2, p, k):
    bins = [0] * k
    for v in xs2:
        idx = (k * v) // p
        if idx >= k:
            idx = k - 1
        bins[idx] += 1
    return bins


def chi2_stat(counts):
    N = sum(counts)
    k = len(counts)
    E = N / k
    return sum((o - E) ** 2 / E for o in counts)


def exact_multinomial_tail_k5(counts):
    """Exact uniform-multinomial upper tail for sum(c_i^2) >= obs."""
    k = len(counts)
    N = sum(counts)
    obs_sq = sum(c * c for c in counts)
    fact = [math.factorial(i) for i in range(N + 1)]
    total = 0
    vals = [0] * k

    def rec(pos, rem, maxv):
        nonlocal total
        if pos == k - 1:
            if rem <= maxv:
                vals[pos] = rem
                sq = sum(v * v for v in vals)
                if sq >= obs_sq:
                    denom = 1
                    freq = {}
                    for v in vals:
                        denom *= fact[v]
                        freq[v] = freq.get(v, 0) + 1
                    mult = fact[k]
                    for m in freq.values():
                        mult //= fact[m]
                    total += mult * (fact[N] // denom)
            return
        upper = min(maxv, rem)
        for v in range(upper, -1, -1):
            vals[pos] = v
            rec(pos + 1, rem - v, v)

    rec(0, N, N)
    return total / (k ** N), total


def exact_multinomial_tail_dp(counts):
    """Exact uniform-multinomial upper tail via capped sum-of-squares DP.

    Returns (probability, numerator) for P(sum(c_i^2) >= observed).
    """
    k = len(counts)
    N = sum(counts)
    thr = sum(c * c for c in counts)
    comb_table = [[0] * (N + 1) for _ in range(N + 1)]
    for n in range(N + 1):
        for r in range(n + 1):
            comb_table[n][r] = math.comb(n, r)
    dp = [{} for _ in range(N + 1)]
    dp[0][0] = 1
    for _ in range(k):
        new = [{} for _ in range(N + 1)]
        for t_prev in range(N + 1):
            dprev = dp[t_prev]
            if not dprev:
                continue
            for c in range(N - t_prev + 1):
                t_new = t_prev + c
                factor = comb_table[t_new][c]
                c2 = c * c
                target = new[t_new]
                for s_prev, val in dprev.items():
                    s_new = s_prev + c2
                    if s_new > thr:
                        s_new = thr
                    target[s_new] = target.get(s_new, 0) + val * factor
        dp = new
    num = dp[N].get(thr, 0)
    return num / (k ** N), num


def monte_carlo_tail(counts, n_samples, seed):
    N = sum(counts)
    k = len(counts)
    obs_sq = sum(c * c for c in counts)
    rng = random.Random(seed)
    exceed = 0
    chi2s = []
    for _ in range(n_samples):
        sample = [0] * k
        for _ in range(N):
            sample[rng.randrange(k)] += 1
        sq = sum(c * c for c in sample)
        if sq >= obs_sq:
            exceed += 1
        chi2s.append(k * sq / N - N)
    chi2s.sort()
    crit_idx = int(0.99 * (n_samples - 1))
    return {
        'samples': n_samples,
        'seed': seed,
        'exceed': exceed,
        'p_value': exceed / n_samples,
        'alpha_0_01_empirical_critical_chi2': chi2s[crit_idx],
    }


def main():
    rows = []
    all_torsion_ok = True
    for p in PRIMES:
        b, r = find_curve(p)
        p3 = p ** 3
        G = None
        for x in range(p):
            f = (x * x % p * x + x + b) % p
            if f == 0:
                G = (x, 0)
                break
            if pow(f, (p - 1) // 2, p) == 1:
                y = pow(f, (p + 1) // 4, p) if p % 4 == 3 else None
                if y is None:
                    # Tonelli-Shanks
                    q, s = p - 1, 0
                    while q % 2 == 0:
                        q //= 2
                        s += 1
                    z = 2
                    while pow(z, (p - 1) // 2, p) != p - 1:
                        z += 1
                    c = pow(z, q, p)
                    yy = pow(f, (q + 1) // 2, p)
                    tt = pow(f, q, p)
                    m = s
                    while tt != 1:
                        i = 1
                        t2 = tt * tt % p
                        while t2 != 1:
                            t2 = t2 * t2 % p
                            i += 1
                        bb = pow(c, 1 << (m - i - 1), p)
                        yy = yy * bb % p
                        c = bb * bb % p
                        tt = tt * c % p
                        m = i
                    y = yy
                G = (x, min(y, p - y))
                break
        if G is None:
            raise RuntimeError('no point')
        N = (r - 1) // 2
        P = None
        xs2 = []
        curve_viol = 0
        for n in range(1, N + 1):
            P = affine_add(P, G, 1, b, p) if P is not None else G
            xq, yq = lift_r_torsion(P[0], P[1], p, b, r)
            if (yq * yq - (xq * xq % p3 * xq + xq + b)) % p3 != 0:
                curve_viol += 1
            if psi_derivs(xq, yq, r, 1, b, p3)[0] % p3 != 0:
                curve_viol += 1
            if affine_mul(r, (xq, yq), 1, b, p3) is not None:
                curve_viol += 1
            if xq % p != P[0] or yq % p != P[1]:
                curve_viol += 1
            xs2.append(digits(xq, p)[2])
        if curve_viol:
            all_torsion_ok = False
        row = {'p': p, 'b': b, 'r': r, 'N': N, 'violations': curve_viol}
        for k in (5, 10):
            cts = bin_counts(xs2, p, k)
            chi2 = chi2_stat(cts)
            pval = chi2_sf(chi2, k - 1)
            row[f'bins{k}'] = cts
            row[f'chi2_{k}bin'] = chi2
            row[f'pvalue_{k}bin'] = pval
        rows.append(row)

    p251 = next(row for row in rows if row['p'] == 251)
    exact5, exact5_num = exact_multinomial_tail_k5(p251['bins5'])
    exact5_dp, exact5_dp_num = exact_multinomial_tail_dp(p251['bins5'])
    exact10_dp, exact10_dp_num = exact_multinomial_tail_dp(p251['bins10'])
    exact5_crosscheck = (exact5_num == exact5_dp_num)
    mc5 = monte_carlo_tail(p251['bins5'], MC_SAMPLES,
                           MC_SEED_BASE + 251 * 100 + 5)
    mc10 = monte_carlo_tail(p251['bins10'], MC_SAMPLES,
                            MC_SEED_BASE + 251 * 100 + 10)
    below_5 = p251['pvalue_5bin'] < 0.01
    below_10 = p251['pvalue_10bin'] < 0.01
    below_exact5 = exact5 < 0.01
    below_exact10 = exact10_dp < 0.01
    below_mc5 = mc5['p_value'] <= 0.01
    below_mc10 = mc10['p_value'] <= 0.01

    detail = {
        'task': TASK,
        'rows': rows,
        'p251_exact_multinomial_5bin': {
            'p_value': exact5,
            'numerator': str(exact5_num),
            'denominator': str(5 ** sum(p251['bins5'])),
            'observed_sumsq': sum(c * c for c in p251['bins5']),
            'dp_crosscheck': exact5_crosscheck,
        },
        'p251_exact_multinomial_10bin': {
            'p_value': exact10_dp,
            'numerator': str(exact10_dp_num),
            'denominator': str(10 ** sum(p251['bins10'])),
            'observed_sumsq': sum(c * c for c in p251['bins10']),
        },
        'p251_monte_carlo_5bin': mc5,
        'p251_monte_carlo_10bin': mc10,
    }
    print('DETAIL_JSON: ' + json.dumps(detail, sort_keys=True,
                                      separators=(',', ':')))
    out = {
        'ok': True,
        'task': TASK,
        'curves_count': len(rows),
        'all_torsion_ok': bool(all_torsion_ok),
        'mc_samples': MC_SAMPLES,
        'p251_5bin_counts': ','.join(str(x) for x in p251['bins5']),
        'p251_10bin_counts': ','.join(str(x) for x in p251['bins10']),
        'p251_chi2_5bin': round(p251['chi2_5bin'], 12),
        'p251_pvalue_5bin_df4': round(p251['pvalue_5bin'], 12),
        'p251_chi2_10bin': round(p251['chi2_10bin'], 12),
        'p251_pvalue_10bin_df9': round(p251['pvalue_10bin'], 12),
        'p251_exact_multinomial_tail_5bin': round(exact5, 12),
        'p251_exact_multinomial_tail_10bin': round(exact10_dp, 12),
        'p251_exact_5bin_enum_dp_match': bool(exact5_crosscheck),
        'p251_mc_pvalue_5bin': round(mc5['p_value'], 12),
        'p251_mc_exceed_5bin': mc5['exceed'],
        'p251_mc_pvalue_10bin': round(mc10['p_value'], 12),
        'p251_mc_exceed_10bin': mc10['exceed'],
        'p251_below_001_5bin_df4': bool(below_5),
        'p251_below_001_10bin_df9': bool(below_10),
        'p251_below_001_exact5': bool(below_exact5),
        'p251_below_001_exact10': bool(below_exact10),
        'p251_below_001_mc5': bool(below_mc5),
        'p251_below_001_mc10': bool(below_mc10),
    }
    for row in rows:
        p = row['p']
        out[f'chi2_5bin_{p}'] = round(row['chi2_5bin'], 12)
        out[f'pvalue_5bin_{p}'] = round(row['pvalue_5bin'], 12)
        out[f'chi2_10bin_{p}'] = round(row['chi2_10bin'], 12)
        out[f'pvalue_10bin_{p}'] = round(row['pvalue_10bin'], 12)
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True,
                                             separators=(',', ':')))


if __name__ == '__main__':
    main()

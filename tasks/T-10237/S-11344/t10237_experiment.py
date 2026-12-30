#!/usr/bin/env python3
"""T-10237: shift-minimised Mordell lift height on certified j=0 curves.

Deterministic pure-Python experiment on j=0 curves E_b: y^2 = x^3 + b over
F_p for k = 16..32, comparing pseudo-Mersenne primes p = 2^k - c with
same-bit-size control primes p === 1 (mod 3).  For each certified prime-order
curve and seeded point Q = [s]P, measures

  H_shift = min_{m,n in [-M,M]} |(Y + n p)^2 - (X + m p)^3|,  M = 16,

and reports the height exponent alpha = log(H_shift)/log(p), ratios to p^2
and p^3, and pseudo-Mersenne vs control differences per k.

Curve certification (no O(p) point count):
  * p === 1 (mod 3), Cornacchia gives 4p = L^2 + 27 M_cm^2 with L === 1 mod 3.
  * The CM trace set for j = 0 is {+-L, +-(L +- 9 M_cm)/2}; candidate prime
    orders r = p + 1 - t lie in the Hasse interval.
  * For a cubic point P with [r]P = O and r prime, ord(P)=r divides #E.
    Since #E is in the Hasse interval of width 4*sqrt(p) < r (r^2 > 16p),
    #E = r uniquely (cofactor 1).
  * phi(x,y) = (rho*x, y) with rho^3=1 mod p is checked, and
    phi(P) = [lambda]P is checked with lambda^2 + lambda + 1 = 0 mod r.

Final stdout line is a scalar-only ECDLP_RESULT_JSON object.  No runtime is
included in that JSON so sandbox reproduction is exact.
"""
import json
import math
import random
import sys
import time

SEED = 10237
M = 16
BOX_SIZE = (2 * M + 1) ** 2
KS = list(range(16, 33))
POINT_SEEDS = (1, 2, 3, 5)
CURVES_PER_KIND = 2


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # Deterministic Miller-Rabin bases for 64-bit integers.
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def modsqrt(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    v = pow(a, (p - 1) // 2, p)
    return -1 if v == p - 1 else v


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        slope = (3 * x1 * x1) * pow((2 * y1) % p, p - 2, p) % p
    else:
        slope = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (slope * slope - x1 - x2) % p
    y3 = (slope * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def cornacchia_LM(p):
    """Return (L, M) with 4p = L^2 + 27 M^2, L > 0, L == 1 mod 3."""
    s = modsqrt((-27) % p, p)
    if s is None:
        return None
    x = s if s % 2 == 1 else s + p
    if x > 2 * p:
        x = 4 * p - x
    a, b = 4 * p, x
    limit = math.isqrt(4 * p)
    while b >= limit:
        a, b = b, a % b
    L = b
    rem = 4 * p - L * L
    if rem < 0 or rem % 27 != 0:
        return None
    rest = rem // 27
    M = math.isqrt(rest)
    if M * M != rest or M == 0:
        return None
    if L % 3 == 2:
        L = -L
    if L < 0:
        L = -L
    if L % 3 != 1:
        return None
    return L, M


def build_certified_curve(p, rng):
    if p % 3 != 1:
        return None
    lm = cornacchia_LM(p)
    if lm is None:
        return None
    L, Mcm = lm
    traces = set()
    for t in (L, -L, (L + 9 * Mcm) // 2, -(L + 9 * Mcm) // 2,
              (L - 9 * Mcm) // 2, -(L - 9 * Mcm) // 2):
        if t * t <= 4 * p:
            traces.add(t)
    rho = None
    for a in range(2, 200):
        cand = pow(a, (p - 1) // 3, p)
        if cand != 1:
            rho = cand
            break
    if rho is None or (rho * rho + rho + 1) % p != 0:
        return None
    candidates = sorted({p + 1 - t for t in traces})
    for r in candidates:
        if r <= 0 or r * r <= 16 * p:
            continue
        if r % 3 != 1 or not is_prime(r):
            continue
        d = modsqrt((-3) % r, r)
        if d is None:
            continue
        inv2 = pow(2, r - 2, r)
        lambdas = [((-1 + d) * inv2) % r, ((-1 - d) * inv2) % r]
        for _try in range(100):
            b = rng.randrange(1, p)
            P = None
            for _ in range(256):
                x = rng.randrange(0, p)
                alpha = (x * x * x + b) % p
                if legendre(alpha, p) != 1:
                    continue
                y = modsqrt(alpha, p)
                if y == 0:
                    continue
                P = (x, y)
                break
            if P is None:
                continue
            if ec_mul(r, P, p) is not None:
                continue
            phiP = ((rho * P[0]) % p, P[1])
            lam = None
            for lv in lambdas:
                if ec_mul(lv, P, p) == phiP:
                    lam = lv
                    break
            if lam is None:
                continue
            # Recheck all certification facts.
            if not is_prime(r) or r * r <= 16 * p:
                continue
            if (r - (p + 1)) ** 2 > 4 * p:
                continue
            if pow(rho, 3, p) != 1 or rho == 1:
                continue
            if (lam * lam + lam + 1) % r != 0:
                continue
            return {
                'p': p, 'r': r, 'b': b, 'P': P, 'rho': rho,
                'lambda': lam, 'L': L, 'M_cm': Mcm,
            }
    return None


def pm_candidates(k):
    base = 1 << k
    out = []
    if k % 2 == 0:
        # 2^k === 1 mod 3, so c === 0 mod 3 and c odd.
        cs = [c for c in range(3, 20000, 6)]
    else:
        # 2^k === 2 mod 3, so c === 1 mod 3 and c odd.
        cs = [c for c in range(1, 20000, 6)]
    for c in cs:
        p = base - c
        if p > 3 and p % 3 == 1 and is_prime(p):
            out.append((p, c))
    return out


def control_candidates(k, rng, want=4000):
    out = []
    seen = set()
    for _ in range(200000):
        p = rng.getrandbits(k) | (1 << (k - 1)) | 1
        if p % 3 == 1 and p not in seen and is_prime(p):
            seen.add(p)
            out.append((p, None))
            if len(out) >= want:
                break
    return out


def shift_min(p, X, Y):
    xs = [X + mm * p for mm in range(-M, M + 1)]
    x3s = [x * x * x for x in xs]
    ys = [Y + nn * p for nn in range(-M, M + 1)]
    y2s = [y * y for y in ys]
    best = None
    best_mn = (0, 0)
    for mi, x3 in enumerate(x3s):
        for ni, y2 in enumerate(y2s):
            B = y2 - x3
            aB = B if B >= 0 else -B
            if best is None or aB < best:
                best = aB
                best_mn = (mi - M, ni - M)
    return best, best_mn


def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    records = []
    violations = 0

    for k in KS:
        per_kind = {'pm': [], 'ctrl': []}
        pm_cands = pm_candidates(k)
        ctrl_cands = control_candidates(k, rng)
        for kind, cands in (('pm', pm_cands), ('ctrl', ctrl_cands)):
            idx = 0
            while len(per_kind[kind]) < CURVES_PER_KIND and idx < len(cands):
                p, c = cands[idx]
                idx += 1
                info = build_certified_curve(p, rng)
                if info is None:
                    continue
                p_use = info['p']
                P = info['P']
                r = info['r']
                point_rows = []
                for s in POINT_SEEDS:
                    Q = ec_mul(s, P, p_use)
                    X, Y = Q
                    minB, (mm, nn) = shift_min(p_use, X, Y)
                    if minB == 0:
                        violations += 1
                        alpha = None
                    else:
                        alpha = math.log(minB) / math.log(p_use)
                    p2 = p_use * p_use
                    p3 = p2 * p_use
                    point_rows.append({
                        'seed': s, 'min_abs_B': minB,
                        'argmin_m': mm, 'argmin_n': nn,
                        'alpha': alpha,
                        'ratio_p2': minB / p2,
                        'ratio_p3': minB / p3,
                        'Q': Q,
                    })
                rec = {
                    'k': k, 'kind': kind, 'p': p_use, 'c': c, 'r': r,
                    'b': info['b'], 'P': P, 'rho': info['rho'],
                    'lambda': info['lambda'], 'points': point_rows,
                    'r_gt_4sqrtp': r * r > 16 * p_use,
                    'hasse_contains_r': (r - (p_use + 1)) ** 2 <= 4 * p_use,
                    'phi_checked': True,
                }
                if not rec['r_gt_4sqrtp'] or not rec['hasse_contains_r']:
                    violations += 1
                records.append(rec)
                per_kind[kind].append(rec)

        def stats(rows):
            alphas = [pt['alpha'] for rec in rows for pt in rec['points']
                      if pt['alpha'] is not None]
            ratios2 = [pt['ratio_p2'] for rec in rows for pt in rec['points']]
            ratios3 = [pt['ratio_p3'] for rec in rows for pt in rec['points']]
            return {
                'n_curves': len(rows),
                'n_points': sum(len(rec['points']) for rec in rows),
                'mean_alpha': sum(alphas) / len(alphas) if alphas else None,
                'min_alpha': min(alphas) if alphas else None,
                'max_alpha': max(alphas) if alphas else None,
                'mean_ratio_p2': sum(ratios2) / len(ratios2) if ratios2 else None,
                'mean_ratio_p3': sum(ratios3) / len(ratios3) if ratios3 else None,
                'global_min_abs_B': min(
                    pt['min_abs_B'] for rec in rows for pt in rec['points']
                ) if rows else None,
            }

        sm = stats(per_kind['pm'])
        sc = stats(per_kind['ctrl'])
        if sm['n_curves'] < CURVES_PER_KIND or sc['n_curves'] < CURVES_PER_KIND:
            violations += 1
        delta = None
        if sm['mean_alpha'] is not None and sc['mean_alpha'] is not None:
            delta = sm['mean_alpha'] - sc['mean_alpha']
        print(
            'k=%d pm=%.6f ctrl=%.6f delta=%s box=%d pm_p3=%.6g ctrl_p3=%.6g'
            % (
                k, sm['mean_alpha'] if sm['mean_alpha'] is not None else -1,
                sc['mean_alpha'] if sc['mean_alpha'] is not None else -1,
                ('%.6f' % delta) if delta is not None else 'None',
                BOX_SIZE,
                sm['mean_ratio_p3'] if sm['mean_ratio_p3'] is not None else -1,
                sc['mean_ratio_p3'] if sc['mean_ratio_p3'] is not None else -1,
            )
        )
        per_kind['pm'] = sm
        per_kind['ctrl'] = sc
        per_kind['delta'] = delta
        # store per-k stats keyed by k for final JSON
        if k == KS[0]:
            pass
        globals().setdefault('_PER_K', {})[k] = per_kind

    all_points = [pt for rec in records for pt in rec['points']]
    all_alphas = [pt['alpha'] for pt in all_points if pt['alpha'] is not None]
    pm_points = [pt for rec in records if rec['kind'] == 'pm'
                 for pt in rec['points']]
    ctrl_points = [pt for rec in records if rec['kind'] == 'ctrl'
                   for pt in rec['points']]
    pm_alphas = [pt['alpha'] for pt in pm_points if pt['alpha'] is not None]
    ctrl_alphas = [pt['alpha'] for pt in ctrl_points if pt['alpha'] is not None]
    pm_ratio3 = [pt['ratio_p3'] for pt in pm_points]
    ctrl_ratio3 = [pt['ratio_p3'] for pt in ctrl_points]
    pm_ratio2 = [pt['ratio_p2'] for pt in pm_points]
    ctrl_ratio2 = [pt['ratio_p2'] for pt in ctrl_points]
    per_k_deltas = [_PER_K[k]['delta'] for k in KS
                    if _PER_K[k]['delta'] is not None]

    out = {
        'ok': violations == 0,
        'seed': SEED,
        'box_halfwidth': M,
        'box_size': BOX_SIZE,
        'curve_count': len(records),
        'point_count': len(all_points),
        'all_r_certified': all(rec['r_gt_4sqrtp'] and rec['hasse_contains_r']
                               for rec in records),
        'all_phi_checked': all(rec['phi_checked'] for rec in records),
        'mean_alpha_overall': sum(all_alphas) / len(all_alphas),
        'min_alpha_overall': min(all_alphas),
        'max_alpha_overall': max(all_alphas),
        'mean_alpha_pm': sum(pm_alphas) / len(pm_alphas),
        'mean_alpha_control': sum(ctrl_alphas) / len(ctrl_alphas),
        'delta_mean_alpha_pm_minus_control':
            (sum(pm_alphas) / len(pm_alphas)) -
            (sum(ctrl_alphas) / len(ctrl_alphas)),
        'min_delta_alpha_per_k': min(per_k_deltas),
        'max_delta_alpha_per_k': max(per_k_deltas),
        'mean_ratio_p2_overall':
            (sum(pm_ratio2) + sum(ctrl_ratio2)) /
            (len(pm_ratio2) + len(ctrl_ratio2)),
        'mean_ratio_p3_pm': sum(pm_ratio3) / len(pm_ratio3),
        'mean_ratio_p3_control': sum(ctrl_ratio3) / len(ctrl_ratio3),
        'delta_ratio_p3_pm_minus_control':
            (sum(pm_ratio3) / len(pm_ratio3)) -
            (sum(ctrl_ratio3) / len(ctrl_ratio3)),
        'violations': violations,
    }
    for k in KS:
        pk = _PER_K[k]
        # Scalar per-k keys (no nested objects).
        out['k%d_pm_alpha' % k] = pk['pm']['mean_alpha']
        out['k%d_ctrl_alpha' % k] = pk['ctrl']['mean_alpha']
        out['k%d_delta_alpha' % k] = pk['delta']

    elapsed = time.perf_counter() - t0
    if elapsed >= 120.0:
        out['ok'] = False
        out['violations'] += 1
    print('ECDLP_RESULT_JSON: ' + json.dumps(out, sort_keys=True))
    return 0 if out['ok'] else 1


if __name__ == '__main__':
    sys.exit(main())

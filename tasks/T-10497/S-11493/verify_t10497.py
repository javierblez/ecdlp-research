#!/usr/bin/env python3
"""
T-10448: Exact collision-time constant of mixed (16,4) adding-doubling vs pure 20-adding
and 3-partition Pollard rho walks on prime-order E(F_p).

Pure-stdlib Python 3 verifier. Certifies curve orders, runs 400 seeded trials per
curve per walk on 4 prime-order curves, verifies every collision's discrete-log
recovery, and computes Welch two-sample z-statistics to test hypothesis clauses
(1)-(3).
"""

import math
import random
import json
import sys

PRIMES = [10007, 15013, 20011, 25013]
SEED_BASE = 20261230
N_TRIALS = 400
A_CURVE = 1  # y^2 = x^3 + x + b
MAX_STEPS = 200000  # safety cap per walk

O = None  # point at infinity


# ---------- number theory ----------

def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    e = pow(a, (p - 1) // 2, p)
    return -1 if e == p - 1 else 1


def tonelli_shanks(n, p):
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
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b = c
        for _ in range(m - i - 1):
            b = (b * b) % p
        r = (r * b) % p
        c = (b * b) % p
        t = (t * c) % p
        m = i


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    w = 2
    while i * i <= n:
        if n % i == 0:
            return False
        i += w
        w = 6 - w
    return True


# ---------- elliptic curve ----------

def point_count(p, b):
    """r_p = p + 1 + sum_x legendre(x^3 + x + b, p)."""
    s = 0
    for x in range(p):
        f = (x * x * x + x + b) % p
        s += legendre(f, p)
    return p + 1 + s


def find_b_p(p):
    """Minimal b >= 1 with non-singular curve and prime order."""
    b = 1
    while True:
        if (4 + 27 * b * b) % p != 0:
            r = point_count(p, b)
            if is_prime(r):
                return b, r
        b += 1


def find_generator(p, b, r):
    """Canonical generator: minimal x >= 0, minimal y >= 0. Any non-O point works
    since r is prime."""
    for x in range(p):
        f = (x * x * x + x + b) % p
        if f == 0:
            return (x, 0)
        if legendre(f, p) == 1:
            y = tonelli_shanks(f, p)
            return (x, min(y, p - y))
    return None


def ec_add(P, Q, p):
    if P is O:
        return Q
    if Q is O:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return O
        lam = (3 * x1 * x1 + A_CURVE) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    if P is O or k == 0:
        return O
    result = O
    addend = P
    kk = k
    while kk > 0:
        if kk & 1:
            result = ec_add(result, addend, p)
        addend = ec_add(addend, addend, p)
        kk >>= 1
    return result


# ---------- walks ----------

def step_A(h, X, u, v, bp, a_br, b_br, r, p):
    """Pure 20-adding: all 20 branches add M_j."""
    X = ec_add(X, bp[h], p)
    u = (u + a_br[h]) % r
    v = (v + b_br[h]) % r
    return X, u, v


def step_B(h, X, u, v, bp, a_br, b_br, r, p):
    """Mixed (16,4): branches 0-15 add, 16-19 double."""
    if h < 16:
        X = ec_add(X, bp[h], p)
        u = (u + a_br[h]) % r
        v = (v + b_br[h]) % r
    else:
        X = ec_add(X, X, p)
        u = (2 * u) % r
        v = (2 * v) % r
    return X, u, v


def step_C(h, X, u, v, P, Q, r, p):
    """Classical 3-partition: 0->+P, 1->+Q, 2->double."""
    if h == 0:
        X = ec_add(X, P, p)
        u = (u + 1) % r
    elif h == 1:
        X = ec_add(X, Q, p)
        v = (v + 1) % r
    else:
        X = ec_add(X, X, p)
        u = (2 * u) % r
        v = (2 * v) % r
    return X, u, v


def run_trial(X0, u0, v0, Q, p, r, P, walk, step_fn, step_args, M):
    """Run one Pollard rho trial until first collision."""
    seen = {X0: (u0 % r, v0 % r)}
    X = X0
    u = u0 % r
    v = v0 % r
    t = 0
    while t < MAX_STEPS:
        t += 1
        h = 0 if X is O else X[0] % M
        X, u, v = step_fn(h, X, u, v, *(step_args + (p,)))
        if X in seen:
            u_j, v_j = seen[X]
            degenerate = (v % r) == (v_j % r)
            k_rec = None
            k_rec_ok = False
            if not degenerate:
                denom = (v - v_j) % r
                if denom != 0:
                    k_rec = ((u_j - u) % r) * pow(denom, -1, r) % r
                    check = ec_mul(k_rec, P, p)
                    k_rec_ok = (check == Q)
            return {
                'T_coll': t,
                'degenerate': degenerate,
                'k_rec': k_rec,
                'k_rec_ok': k_rec_ok,
                'violates_dlog': (not k_rec_ok) if not degenerate else False,
            }
        seen[X] = (u, v)
    return {'timeout': True}


def mean(xs):
    return sum(xs) / len(xs) if xs else 0.0


def var(xs, m):
    n = len(xs)
    if n < 2:
        return 0.0
    return sum((x - m) ** 2 for x in xs) / (n - 1)


def welch_z(mean_a, var_a, n_a, mean_b, var_b, n_b):
    se = math.sqrt(var_a / n_a + var_b / n_b)
    if se == 0:
        return 0.0
    return (mean_a - mean_b) / se



# ============================================================
# T-10497 experiment: negation-map Pollard rho speedup and
# stateless 2-cycle escape rate on prime-order E(F_p)
# ============================================================

PRIMES = [10007, 15013, 20011, 25013]
SEED_BASE = 20261231
N_TRIALS = 200
M = 20
MAX_STEPS = 20000


def canon(X, p):
    """Canonical representative: (x, min(y, p-y))."""
    if X is O:
        return O
    x, y = X
    if y > (p - 1) // 2:
        return (x, p - y)
    return (x, y)


def is_canonical(X, p):
    return canon(X, p) == X


def mult_points(cs, ds, n, P, p, r):
    """M_j = c_j P + d_j Q = (c_j + n d_j) P, precomputed as points."""
    return [ec_mul((cs[j] + n * ds[j]) % r, P, p) for j in range(len(cs))]


def run_walk_A(R0, a0, b0, Mpts, cs, ds, p, r):
    """Standard 20-adding walk: R_{t+1} = R_t + M_{x(R_t) mod 20}."""
    seen = {R0: (0, a0 % r, b0 % r, R0)}
    X = R0
    a = a0 % r
    b = b0 % r
    t = 0
    while t < MAX_STEPS:
        t += 1
        j = 0 if X is O else X[0] % M
        Xnew = ec_add(X, Mpts[j], p)
        a = (a + cs[j]) % r
        b = (b + ds[j]) % r
        if Xnew in seen:
            v, av, bv, Xv = seen[Xnew]
            return {'T': t, 'timeout': False,
                    'coll': (t, v, a, b, av, bv),
                    'X_u': Xnew, 'X_v': Xv, 'steps': t}
        seen[Xnew] = (t, a, b, Xnew)
        X = Xnew
    return {'T': None, 'timeout': True, 'coll': None, 'steps': None}


def run_walk_B(R0, a0, b0, Mpts, cs, ds, p, r):
    """Negation-map 20-adding walk with stateless 1-step look-ahead escape."""
    X = canon(R0, p)
    if X != R0:
        a = (-a0) % r
        b = (-b0) % r
    else:
        a = a0 % r
        b = b0 % r
    s0 = canon(X, p)
    seen = {s0: (0, a, b, X)}
    t = 0
    n_esc = 0
    steps = 0
    while t < MAX_STEPS:
        t += 1
        tR = canon(X, p)
        j = 0 if tR is O else tR[0] % M
        S = ec_add(tR, Mpts[j], p)
        if S is not O and S[1] > (p - 1) // 2 and S[0] % M == j:
            j = (j + 1) % M
            S = ec_add(tR, Mpts[j], p)
            n_esc += 1
        steps += 1
        if is_canonical(X, p):
            a = (a + cs[j]) % r
            b = (b + ds[j]) % r
        else:
            a = (cs[j] - a) % r
            b = (ds[j] - b) % r
        X = S
        s_next = canon(X, p)
        if s_next in seen:
            v, av, bv, Xv = seen[s_next]
            return {'T': t, 'timeout': False,
                    'coll': (t, v, a, b, av, bv),
                    'X_u': X, 'X_v': Xv,
                    'n_esc': n_esc, 'steps': steps}
        seen[s_next] = (t, a, b, X)
    return {'T': None, 'timeout': True, 'coll': None,
            'n_esc': n_esc, 'steps': steps}


def check_collision(n, r, p, u, v, a_u, b_u, a_v, b_v, X_u, X_v):
    """Check exact dlog recovery on a collision (u > v).
    Relation: X_u = s * X_v with s = 1 or -1, and
    (a_u - s*a_v) + n*(b_u - s*b_v) = 0 (mod r)."""
    if X_u == X_v:
        s = 1
    else:
        if ec_add(X_u, X_v, p) is O:
            s = -1
        else:
            return {'relation': 'bad'}
    A = (a_u - s * a_v) % r
    B = (b_u - s * b_v) % r
    if B == 0:
        return {'relation': 'trivial', 'nontrivial': False}
    n_rec = (-A) * pow(B, -1, r) % r
    return {'relation': 'ok', 'nontrivial': True, 'n_rec': n_rec,
            'n': n, 'ok': (n_rec == n)}


def run_trial(p, r, P, k):
    """One trial: seed = SEED_BASE + p + k."""
    rng = random.Random(SEED_BASE + p + k)
    n = rng.randrange(1, r)
    cs = [rng.randrange(1, r) for _ in range(M)]
    ds = [rng.randrange(1, r) for _ in range(M)]
    a0 = rng.randrange(1, r)
    b0 = rng.randrange(1, r)
    Q = ec_mul(n, P, p)
    R0 = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
    Mpts = mult_points(cs, ds, n, P, p, r)
    resA = run_walk_A(R0, a0, b0, Mpts, cs, ds, p, r)
    resB = run_walk_B(R0, a0, b0, Mpts, cs, ds, p, r)
    return {'n': n, 'cs': cs, 'ds': ds, 'a0': a0, 'b0': b0,
            'Q': Q, 'R0': R0, 'resA': resA, 'resB': resB}


def audit_walk(res, n, r, p, label):
    """Audit one walk's collision for exact dlog recovery."""
    out = {'label': label, 'collisions': 0, 'nontrivial': 0,
           'violations': 0, 'trivial': 0, 'bad_relation': 0}
    if res.get('timeout') or res.get('coll') is None:
        return out
    u, v, a_u, b_u, a_v, b_v = res['coll']
    chk = check_collision(n, r, p, u, v, a_u, b_u, a_v, b_v,
                          res['X_u'], res['X_v'])
    if chk.get('relation') == 'bad':
        out['bad_relation'] += 1
        return out
    if not chk.get('nontrivial'):
        out['trivial'] += 1
        return out
    out['nontrivial'] += 1
    if not chk['ok']:
        out['violations'] += 1
    return out


def mean(xs):
    return sum(xs) / len(xs) if xs else 0.0


def var(xs, m):
    n = len(xs)
    if n < 2:
        return 0.0
    return sum((x - m) ** 2 for x in xs) / (n - 1)


def main():
    results = {
        'ok': True,
        'curves': [],
        'total_violations': 0,
        'total_timeouts': 0,
        'clause1': None,
        'clause2': None,
        'clause3': None,
        'clause4': None,
        'all_clauses': None,
    }
    c1_all = True
    c2_all = True
    c3_all = True
    c4_all = True
    for p in PRIMES:
        b_p, r_p = find_b_p(p)
        P = find_generator(p, b_p, r_p)
        curve_rec = {'p': p, 'b_p': b_p, 'r_p': r_p,
                     'P': [P[0], P[1]] if P is not O else None,
                     'trials': []}
        results['curves'].append(curve_rec)
        TA = []
        TB = []
        total_esc = 0
        total_steps = 0
        n_viol = 0
        for k in range(N_TRIALS):
            tr = run_trial(p, r_p, P, k)
            resA = tr['resA']
            resB = tr['resB']
            if resA.get('timeout'):
                results['total_timeouts'] += 1
                continue
            TA.append(resA['T'])
            cbA = audit_walk(resA, tr['n'], r_p, p, 'A')
            n_viol += cbA['violations']
            if resB.get('timeout'):
                results['total_timeouts'] += 1
                continue
            TB.append(resB['T'])
            total_esc += resB['n_esc']
            total_steps += resB['steps']
            cbB = audit_walk(resB, tr['n'], r_p, p, 'B')
            n_viol += cbB['violations']
        mu_A = mean(TA) / math.sqrt(math.pi * r_p / 2.0) if TA else 0.0
        mu_B = mean(TB) / math.sqrt(math.pi * r_p / 4.0) if TB else 0.0
        ratio = (mean(TB) / mean(TA)) if (TA and TB) else 0.0
        if TA and TB:
            mA = mean(TA)
            vA = var(TA, mA)
            nA = len(TA)
            mB = mean(TB)
            vB = var(TB, mB)
            nB = len(TB)
            z = welch_z(mB, vB, nB, mA, vA, nA)
        else:
            z = 0.0
        hat_rho = (total_esc / total_steps) if total_steps else 0.0
        c1 = (n_viol == 0)
        c2 = c1 and (0.90 <= mu_A <= 1.15) and (0.90 <= mu_B <= 1.15)
        c3 = c1 and (0.60 <= ratio <= 0.82) and (z < -5.0)
        c4 = c1 and abs(hat_rho - 0.025) <= 0.006
        c1_all = c1_all and c1
        c2_all = c2_all and c2
        c3_all = c3_all and c3
        c4_all = c4_all and c4
        curve_rec['stats'] = {
            'n_trials_A': len(TA), 'n_trials_B': len(TB),
            'mean_T_A': mean(TA) if TA else None,
            'mean_T_B': mean(TB) if TB else None,
            'mu_A': mu_A, 'mu_B': mu_B,
            'ratio_TB_over_TA': ratio,
            'welch_z_TB_minus_TA': z,
            'hat_rho': hat_rho,
            'escape_count': total_esc, 'walk_B_steps': total_steps,
        }
        curve_rec['clause'] = [c1, c2, c3, c4]
    results['clause1'] = c1_all
    results['clause2'] = c2_all
    results['clause3'] = c3_all
    results['clause4'] = c4_all
    results['all_clauses'] = c1_all and c2_all and c3_all and c4_all
    print(json.dumps(results))
    return results


if __name__ == '__main__':
    main()
